import Canon.AlgebraicTopology.Quasicategory.Yoneda
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Limits.Presheaf

section

universe w u v u₁ u₂ v₁ v₂

open CategoryTheory Limits Opposite Simplicial

namespace SSet

/-- The discrete simplicial set functor is Mathlib's constant simplicial object functor at
`C = Type u`.
Catalogue: ht-con-discrete-simplicial-set-functor. -/
theorem discrete_eq_const : discrete.{u} = SimplicialObject.const (Type u) :=
  rfl

/-- The discrete simplicial set on the empty type has no simplices in any degree: `δ ∅ = ∅`.
Catalogue: ht-con-discrete-simplicial-set-functor. -/
theorem discrete_empty (n : SimplexCategoryᵒᵖ) : IsEmpty ((discrete.obj PEmpty.{u + 1}).obj n) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- A map out of a discrete simplicial set is determined by a function into the vertices: maps
`δ S ⟶ X` correspond to functions `S → X₀`.
Catalogue: ht-con-discrete-simplicial-set-functor. -/
theorem discrete_homEquiv (S : Type u) (X : SSet.{u}) :
    Nonempty ((discrete.obj S ⟶ X) ≃ (S → X _⦋0⦌)) :=
  ⟨{ toFun f s := f.app (op ⦋0⦌) s
     invFun g :=
      { app n := ↾(fun s => X.map (default : n.unop ⟶ ⦋0⦌).op (g s))
        naturality n m θ := by
          ext s
          change X.map _ (g s) = X.map θ (X.map _ (g s))
          rw [← Functor.map_comp_apply]
          exact congrArg (fun φ => X.map φ (g s)) (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) }
     left_inv f := by
       ext n s
       exact (NatTrans.naturality_apply f (default : n.unop ⟶ ⦋0⦌).op s).symm
     right_inv g := by
       funext s
       have h : (default : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) = 𝟙 _ := Subsingleton.elim _ _
       change X.map (default : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌).op (g s) = g s
       rw [h, op_id, Functor.map_id_apply] }⟩

/-- Every `n`-simplex of a discrete simplicial set is the total degeneracy of a vertex.
Catalogue: ht-con-discrete-simplicial-set-functor. -/
theorem discrete_simplex_eq_degeneracy (S : Type u) (n : SimplexCategory)
    (x : (discrete.obj S).obj (op n)) :
    ∃ v : (discrete.obj S) _⦋0⦌, (discrete.obj S).map (default : n ⟶ ⦋0⦌).op v = x :=
  ⟨x, rfl⟩

/-- The objects of the fundamental groupoid `π₁ X` are the vertices of `X`.
Catalogue: ht-con-fundamental-groupoid-functor. -/
theorem fundamentalGroupoidFunctor_obj_equiv (X : SSet.{u}) :
    Nonempty (fundamentalGroupoidFunctor.obj X ≃ X _⦋0⦌) :=
  ⟨(Equiv.ofBijective _ (FreeGroupoid.of_obj_bijective (C := hoFunctor.obj X))).symm.trans
    (hoFunctor.obj.equiv X)⟩

/-- The fundamental groupoid of a simplicial set without vertices is empty (e.g. `π₁ ∅ = ∅`).
Catalogue: ht-con-fundamental-groupoid-functor. -/
theorem fundamentalGroupoidFunctor_isEmpty (X : SSet.{u}) (h : IsEmpty (X _⦋0⦌)) :
    IsEmpty (fundamentalGroupoidFunctor.obj X) :=
  ((Equiv.ofBijective _ (FreeGroupoid.of_obj_bijective (C := hoFunctor.obj X))).symm.trans
    (hoFunctor.obj.equiv X)).isEmpty

/-- The fundamental groupoid functor is left adjoint to the nerve of groupoids: `π₁ ⊣ N`, with
`N G` the nerve of the underlying category of `G`.
Catalogue: ht-con-fundamental-groupoid-functor. -/
theorem fundamentalGroupoidFunctor_adjunction :
    Nonempty (fundamentalGroupoidFunctor.{u} ⊣ Grpd.forgetToCat ⋙ nerveFunctor) :=
  ⟨nerveAdjunction.comp Grpd.freeForgetAdjunction⟩

/-- The edge of `Δ¹` from the vertex `0` to a vertex `v`. -/
private def edgeFromZero (v : Δ[1] _⦋0⦌) : Edge (stdSimplex.obj₀Equiv.symm 0) v :=
  Edge.mk (stdSimplex.edge 1 0 (stdSimplex.obj₀Equiv v) (Fin.zero_le _))
    (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

/-- The fundamental groupoid of `Δ¹` is connected: any two of its objects are joined by a
morphism (in particular the edge `0 → 1` acquires an inverse `1 → 0`).
Catalogue: ht-con-fundamental-groupoid-functor. -/
theorem fundamentalGroupoidFunctor_stdSimplex_one_connected
    (x y : fundamentalGroupoidFunctor.{u}.obj Δ[1]) : Nonempty (x ⟶ y) := by
  have key : ∀ z : fundamentalGroupoidFunctor.{u}.obj Δ[1],
      Nonempty ((FreeGroupoid.mk (Truncated.HomotopyCategory.mk
        (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌)) : fundamentalGroupoidFunctor.obj Δ[1]) ⟶ z) := by
    intro z
    obtain ⟨w, rfl⟩ := (FreeGroupoid.of_obj_bijective (C := hoFunctor.obj Δ[1])).2 z
    obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective w
    exact ⟨FreeGroupoid.homMk (Truncated.HomotopyCategory.homMk (edgeFromZero v).toTruncated)⟩
  obtain ⟨f⟩ := key x
  obtain ⟨g⟩ := key y
  exact ⟨Groupoid.inv f ≫ g⟩

end SSet

namespace CategoryTheory.Presheaf

variable {A : Type u₁} [Category.{v₁} A] {ℰ : Type u₂} [Category.{v₂} ℰ]
  [HasColimitsOfSize.{v₁, max u₁ v₁ v₂ w} ℰ] (Q : A ⥤ ℰ)

/-- The Yoneda extension is left adjoint to the singular functor: `|−|_Q ⊣ Sing_Q`.
Catalogue: ht-def-yoneda-extension. -/
theorem yonedaExtension_adjunction : Nonempty (yonedaExtension.{w} Q ⊣ singular.{w} Q) :=
  ⟨uliftYonedaAdjunction (uliftYoneda.{max w v₂}.leftKanExtension Q)
    (uliftYoneda.{max w v₂}.leftKanExtensionUnit Q)⟩

/-- The Yoneda extension restricts to `Q` on representables: `|y a|_Q ≅ Q a`.
Catalogue: ht-def-yoneda-extension. -/
theorem yonedaExtension_obj_yoneda (a : A) :
    Nonempty ((yonedaExtension.{w} Q).obj (uliftYoneda.{max w v₂}.obj a) ≅ Q.obj a) := by
  have : IsIso (uliftYoneda.{max w v₂}.leftKanExtensionUnit Q) :=
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
      (uliftYoneda.{max w v₂}.leftKanExtension Q)
      (uliftYoneda.{max w v₂}.leftKanExtensionUnit Q)).isIso_hom
  exact ⟨(asIso ((uliftYoneda.{max w v₂}.leftKanExtensionUnit Q).app a)).symm⟩

/-- The Yoneda extension sends the empty presheaf to an initial object of `ℰ`.
Catalogue: ht-def-yoneda-extension. -/
theorem yonedaExtension_isInitial (P : Aᵒᵖ ⥤ Type (max w v₁ v₂))
    (hP : ∀ a, IsEmpty (P.obj a)) : Nonempty (IsInitial ((yonedaExtension.{w} Q).obj P)) := by
  obtain ⟨adj⟩ := yonedaExtension_adjunction.{w} Q
  have h : ∀ F : Aᵒᵖ ⥤ Type (max w v₁ v₂), Subsingleton (P ⟶ F) :=
    fun _ => ⟨fun f g => by ext a x; exact (hP a).elim x⟩
  let d : ∀ F : Aᵒᵖ ⥤ Type (max w v₁ v₂), P ⟶ F := fun _ =>
    { app a := ↾(fun x => (hP a).elim x)
      naturality _ _ _ := by ext x; exact (hP _).elim x }
  exact ⟨IsInitial.ofUniqueHom (fun c => (adj.homEquiv P c).symm (d _))
    (fun c _ => (adj.homEquiv P c).injective (Subsingleton.elim _ _))⟩

end CategoryTheory.Presheaf

namespace SSet

/-- The `1`-simplices of `δ (Fin 2)` are the two elements of `Fin 2`: every degree of a discrete
simplicial set is `S` itself. Catches a codiscrete `δ` (`n ↦ S^{n+1}`, four `1`-simplices here).
Catalogue: ht-con-discrete-simplicial-set-functor. -/
theorem discrete_obj_one_fin_two_equiv :
    Nonempty ((discrete.obj (Fin 2)).obj (op ⦋1⦌) ≃ Fin 2) :=
  ⟨Equiv.refl _⟩

/-- In `π₁ Δ¹` (universe `0`) any two objects are joined by a morphism: the edge `0 → 1` is kept
and inverted. Catches a `π₁` that forgets the edges (the free groupoid on the vertex set, with no
morphism `0 → 1`).
Catalogue: ht-con-fundamental-groupoid-functor. -/
theorem fundamentalGroupoidFunctor_stdSimplex_one_connected_univ_zero :
    ∀ x y : fundamentalGroupoidFunctor.{0}.obj Δ[1], Nonempty (x ⟶ y) :=
  fun x y => fundamentalGroupoidFunctor_stdSimplex_one_connected x y

end SSet

namespace CategoryTheory.Presheaf

/-- For `Q : Discrete Bool → Type` with `Q true = PUnit`, `Q false = PEmpty`, the Yoneda
extension sends `y false` to `Q false = ∅`. Catches an extension that ignores the presheaf (the
constant functor at `colim Q`, a point here).
Catalogue: ht-def-yoneda-extension. -/
theorem yonedaExtension_obj_yoneda_discrete_bool :
    Nonempty ((yonedaExtension.{0}
      (Discrete.functor fun b : Bool => (if b then PUnit.{1} else PEmpty.{1} : Type))).obj
      (uliftYoneda.{0}.obj (Discrete.mk false)) ≅ PEmpty.{1}) :=
  yonedaExtension_obj_yoneda _ _

/-- `|−|_Q ⊣ Sing_Q` for the point-valued `Q : Discrete PUnit → Type`. Catches a singular functor
that forgets its argument (the terminal presheaf): then `|y ∗|_Q ≅ ∗` would map to `∅`.
Catalogue: ht-def-yoneda-extension. -/
theorem yonedaExtension_adjunction_discrete_punit :
    Nonempty (yonedaExtension.{0} ((Functor.const (Discrete PUnit.{1})).obj (PUnit.{1} : Type)) ⊣
      singular.{0} ((Functor.const (Discrete PUnit.{1})).obj (PUnit.{1} : Type))) :=
  yonedaExtension_adjunction _

end CategoryTheory.Presheaf

end
