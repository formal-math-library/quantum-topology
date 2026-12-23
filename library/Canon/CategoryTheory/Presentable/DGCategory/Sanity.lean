import Canon.CategoryTheory.Presentable.DGCategory
import Canon.CategoryTheory.Presentable.DGCategory.Coherence.Sanity
import Canon.CategoryTheory.Presentable.DGCategory.Linearity.Sanity
import Canon.Lemmas.ComplementaryLemmas.StableBridge.Cubes
import Canon.Lemmas.FurtherNotions.StableExample.Nonzero
import Canon.Lemmas.SSet.HomotopyMonoidal
import Canon.Lemmas.SSet.NerveInvertible

/-!
# Tests for stability, monoidal data, their actions and linear functors

An infinity-category is stable by the condition on squares exactly if it is stable.  The derived
infinity-category of the modules over a ring is stable, and not zero unless the ring is.  The nerve of
the truth values is not stable.

Monoidal data make the homotopy category monoidal, and the nerve of a category has monoidal data
exactly if the category is monoidal. A left action makes the homotopy category a module category,
and a module category gives a left action on nerves. The classifying space of a group has monoidal
data only if the group is commutative, and the laws fix the associativity there. On the nerve of a
partial order monoidal data are the structure of a monoid.

A map `F` with a comparison of two actions is a vertex of `SSet.linearFunctors` exactly if `F` has
the required property and the comparison is invertible and respects associativity and units. The
identity functor with the constant comparison is one, for every action, and so is the nerve of a
linear functor between categories on which a monoidal category acts. The point acts on every
infinity-category, and on the nerve of a category the identity functor then has no other comparison:
an element of the centre of a group that is not the unit gives none.
-/

namespace AdditionalLemmas.DGCategorySanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open NerveAction CoherenceSanity MonoidalLeftAction

universe u

section Stable

open FurtherTheory.DerivedInfinityCategory InfinityCat

/-- The condition on squares makes an infinity-category with a zero object, finite colimits and finite
limits stable: it has fibres and cofibres, and the squares with a zero object at a corner are pullbacks
exactly if they are pushouts. -/
theorem isStable_iff_isStableCategory {X : SSet.{u}} : IsStable X ↔ IsStableCategory X :=
  ComplementaryLemmas.isStable_iff_isStableCategory

/-- The derived infinity-category of the modules over a ring is stable. -/
theorem isStable_derived (R : Type u) [Ring R] :
    IsStable (derivedInfinityCategory (ModuleCat.{u} R)) :=
  isStable_iff_isStableCategory.2 (isStableCategory_derivedInfinityCategory _)

/-- A stable infinity-category may have objects that are not zero, as that of the integers does. -/
theorem exists_isStable_not_isHomInitial :
    ∃ (X : SSet.{1}) (x : X _⦋0⦌), IsStable X ∧ ¬ IsHomInitial X x :=
  have ⟨x, hx⟩ := FurtherNotions.StableExample.exists_not_isHomInitial_derived ℤ
  ⟨_, x, isStable_derived ℤ, hx⟩

/-- The nerve of the truth values is not stable, as it has no zero object. -/
theorem not_isStable_truth : ¬ IsStable (nerve Bool) := fun h => by
  obtain ⟨z, hz⟩ := h.2.1
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective z
  have := (isZeroVertex_nerve_iff_isZero x).1 hz
  exact absurd (leOfHom (this.from_ true ≫ this.to_ false)) (by decide)

end Stable

section Nerve

variable (E : Type u) [Category.{u} E] [MonoidalCategory E]

/-- The right unitor of a monoidal category, for the functor that puts the unit in second place. -/
def rightUnitorIso : Prod.sectL E (𝟙_ E) ⋙ tensor E ≅ 𝟭 E :=
  NatIso.ofComponents (fun x => ρ_ x)
    fun f => (congrArg (· ≫ _) (tensorHom_id f _)).trans (rightUnitor_naturality f)

/-- The left unitor of a monoidal category, for the functor that puts the unit in first place. -/
def leftUnitorIso : Prod.sectR (𝟙_ E) E ⋙ tensor E ≅ 𝟭 E :=
  NatIso.ofComponents (fun x => λ_ x)
    fun f => (congrArg (· ≫ _) (id_tensorHom _ f)).trans (leftUnitor_naturality f)

/-- A monoidal category gives monoidal data on its nerve. -/
noncomputable def nerveMonoidal : MonoidalData (nerve E) where
  tensor := nerveTwo (tensor E)
  unit := nerveEquiv.symm (𝟙_ E)
  associator := assocHomotopy (associatorNatIso E).hom
  leftUnitor := leftHomotopy (leftUnitorIso E).hom
  rightUnitor := rightHomotopy (rightUnitorIso E).hom
  invertible := ⟨componentwiseInvertible_homotopyOn _ _ _ _,
    componentwiseInvertible_homotopyOn _ _ _ _, componentwiseInvertible_homotopyOn _ _ _ _⟩
  coherent := isCoherent_nerve_of_action E E

/-- Monoidal data make the homotopy category monoidal. -/
noncomputable abbrev homotopyMonoidal {C : SSet.{u}} (μ : MonoidalData C) :
    MonoidalCategory (Ho C) :=
  μ.coherent.monoidalCategory μ.invertible.1 μ.invertible.2.1 μ.invertible.2.2

/-- The nerve of a category has monoidal data exactly if the category is monoidal. -/
theorem nonempty_monoidalData_nerve_iff (F : Type u) [Category.{u} F] :
    Nonempty (MonoidalData (nerve F)) ↔ Nonempty (MonoidalCategory F) :=
  ⟨fun ⟨μ⟩ =>
    letI := homotopyMonoidal μ
    let e : Ho (nerve F) ≌ F := Cat.equivOfIso ((asIso nerveAdjunction.counit).app (Cat.of F))
    ⟨Monoidal.transport e⟩,
    fun ⟨_⟩ => ⟨nerveMonoidal F⟩⟩

/-- A left action makes the homotopy category of `M` a module category over that of `C`. -/
noncomputable abbrev homotopyAction {C M : SSet.{u}} {μ : MonoidalData C} (A : μ.LeftAction M) :
    letI := homotopyMonoidal μ
    MonoidalLeftAction (Ho C) (Ho M) :=
  μ.coherent.leftAction μ.invertible.1 μ.invertible.2.1 μ.invertible.2.2 A.coherent
    A.invertible.1 A.invertible.2

variable (D : Type u) [Category.{u} D] [MonoidalLeftAction E D]

/-- The associativity of the action of a monoidal category. -/
def actionAssoc : (prod.associativity E E D).inverse ⋙ (tensor E).prod (𝟭 D) ⋙ actionFunctor E D ≅
    (𝟭 E).prod (actionFunctor E D) ⋙ actionFunctor E D :=
  NatIso.ofComponents (fun p => actionAssocIso p.1 p.2.1 p.2.2)
    fun f => actionAssocIso_hom_naturality f.1 f.2.1 f.2.2

/-- The unit of the action of a monoidal category. -/
def actionUnit : Prod.sectR (𝟙_ E) D ⋙ actionFunctor E D ≅ 𝟭 D :=
  NatIso.ofComponents (fun d => actionUnitIso d)
    fun f => (congrArg (· ≫ _) (id_actionHom _ f)).trans (actionUnitIso_hom_naturality f).symm

/-- The action of a monoidal category gives a left action on nerves. -/
noncomputable def nerveAction : (nerveMonoidal E).LeftAction (nerve D) where
  act := nerveTwo (actionFunctor E D)
  associator := assocHomotopy (actionAssoc E D).hom
  unitor := leftHomotopy (actionUnit E D).hom
  invertible := ⟨componentwiseInvertible_homotopyOn _ _ _ _,
    componentwiseInvertible_homotopyOn _ _ _ _⟩
  coherent := isCoherent_nerve_of_action E D

end Nerve

section Group

variable {G : Type}

/-- If the classifying space of a group has monoidal data, then the group is commutative. -/
theorem mul_comm_of_monoidalData [Group G] (μ : MonoidalData (nerve (SingleObj G))) (c d : G) :
    c * d = d * c := by
  let ed (a : G) : Edge μ.unit μ.unit := nerve.homEquiv.symm a
  let L (a : G) : G := element (mapEdge μ.tensor (.id μ.unit) (ed a))
  let R (a : G) : G := element (mapEdge μ.tensor (ed a) (.id μ.unit))
  have h₀ (a : G) : element (ed a) = a :=
    nerve.homEquiv.apply_symm_apply (show nerveEquiv μ.unit ⟶ nerveEquiv μ.unit from a)
  have h₁ (a b : G) : L a * R b = R b * L a :=
    edgeClass_comp_nerve_iff.1 (mapClass_comp_comm μ.tensor (ed b) (ed a))
  have h₂ (a : G) : element (μ.leftUnitor.component μ.unit) * L a =
      a * element (μ.leftUnitor.component μ.unit) := by
    have h : _ * element ((ed a).map _) = element ((ed a).map (𝟙 _)) * _ :=
      homEquiv_naturality μ.leftUnitor (ed a)
    rw [element_eq_of_edge (e' := mapEdge μ.tensor (.id μ.unit) (ed a)),
      element_eq_of_edge (e := (ed a).map (𝟙 _)) (e' := ed a) rfl] at h
    · exact h.trans (congrArg (· * _) (h₀ a))
    · exact congrArg (fun v => μ.tensor.app _ (v, (ed a).edge)) (const_app_one μ.unit (ed a).edge)
  have h₃ (a : G) : element (μ.rightUnitor.component μ.unit) * R a =
      a * element (μ.rightUnitor.component μ.unit) := by
    have h : _ * element ((ed a).map _) = element ((ed a).map (𝟙 _)) * _ :=
      homEquiv_naturality μ.rightUnitor (ed a)
    rw [element_eq_of_edge (e' := mapEdge μ.tensor (ed a) (.id μ.unit)),
      element_eq_of_edge (e := (ed a).map (𝟙 _)) (e' := ed a) rfl] at h
    · exact h.trans (congrArg (· * _) (h₀ a))
    · exact congrArg (fun v => μ.tensor.app _ ((ed a).edge, v)) (const_app_one μ.unit (ed a).edge)
  have h₄ (a : G) : ∃ b, L b = a := ⟨element (μ.leftUnitor.component μ.unit) * a *
    (element (μ.leftUnitor.component μ.unit))⁻¹, by
      rw [← mul_right_inj (element (μ.leftUnitor.component μ.unit)), h₂, inv_mul_cancel_right]⟩
  have h₅ (a : G) : ∃ b, R b = a := ⟨element (μ.rightUnitor.component μ.unit) * a *
    (element (μ.rightUnitor.component μ.unit))⁻¹, by
      rw [← mul_right_inj (element (μ.rightUnitor.component μ.unit)), h₃, inv_mul_cancel_right]⟩
  obtain ⟨a, rfl⟩ := h₄ c
  obtain ⟨b, rfl⟩ := h₅ d
  exact h₁ a b

/-- The multiplication of a commutative group gives monoidal data on its classifying space. -/
noncomputable def mulData (G : Type) [CommGroup G] : MonoidalData (nerve (SingleObj G)) where
  tensor := nerveTwo (mulFunctor G)
  unit := nerveEquiv.symm (SingleObj.star G)
  associator := assocHomotopy (scalarAssoc 1)
  leftUnitor := leftHomotopy (scalarLeft 1)
  rightUnitor := rightHomotopy (scalarRight 1)
  invertible := ⟨componentwiseInvertible_homotopyOn _ (asIso (scalarAssoc 1)) _ _,
    componentwiseInvertible_homotopyOn _ (asIso (scalarLeft 1)) _ _,
    componentwiseInvertible_homotopyOn _ (asIso (scalarRight 1)) _ _⟩
  coherent := (isCoherent_scalar_iff (1 : G) 1 1 1).2 ⟨rfl, mul_one 1⟩

/-- The classifying space of a group has monoidal data exactly if the group is commutative. -/
theorem nonempty_monoidalData_iff [Group G] :
    Nonempty (MonoidalData (nerve (SingleObj G))) ↔ ∀ a b : G, a * b = b * a :=
  ⟨fun ⟨μ⟩ => mul_comm_of_monoidalData μ, fun h =>
    letI : CommGroup G := { ‹Group G› with mul_comm := h }
    ⟨mulData G⟩⟩

/-- The classifying space of the symmetric group on three letters has no monoidal data. -/
theorem isEmpty_monoidalData_perm :
    IsEmpty (MonoidalData (nerve (SingleObj (Equiv.Perm (Fin 3))))) :=
  ⟨fun μ => absurd (mul_comm_of_monoidalData μ (.swap 0 1) (.swap 1 2)) (by decide)⟩

variable [CommGroup G]

/-- Monoidal data whose product is the multiplication of a commutative group have the trivial
associativity. -/
theorem element_associator_eq_one (μ : MonoidalData (nerve (SingleObj G)))
    (h : μ.tensor = nerveTwo (mulFunctor G)) (x : (nerve (SingleObj G) ⊗
      (nerve (SingleObj G) ⊗ nerve (SingleObj G)) : SSet) _⦋0⦌) :
    element (μ.associator.component x) = 1 := by
  obtain ⟨t, u, α, l, r, _, k⟩ := μ
  obtain rfl : t = _ := h
  have e (y) : element (α.component y) = element (α.component x) :=
    congrArg (fun v => element (α.component v)) (Subsingleton.elim (α := _ × (_ × _)) y x)
  let v := (nerveTwo (mulFunctor G)).app (op ⦋0⦌) (u, u)
  have p : element (.id u) * element (α.component (u, u, u)) * element (α.component (u, v, u)) *
      (element (α.component (u, u, u)) * element (.id u)) =
        element (α.component (u, u, v)) * element (α.component (v, u, u)) :=
    (pentagon_nerve_iff (homEquiv_mapEdge (mulFunctor G) (α.component (u, u, u)) (.id u)) rfl
      (homEquiv_mapEdge (mulFunctor G) (.id u) (α.component (u, u, u))) rfl rfl).1
        (k.pentagon u u u u)
  have i : element (.id u) = (1 : G) := nerve.homEquiv_id u
  rw [i, e (u, u, u), e (u, v, u), e (u, u, v), e (v, u, u)] at p
  simpa using p

/-- For a left action by the multiplication of a commutative group, the associativity and the unit
are inverse to each other. -/
theorem element_associator_mul_unitor (A : (mulData G).LeftAction (nerve (SingleObj G)))
    (h : A.act = nerveTwo (mulFunctor G)) (x : (nerve (SingleObj G) ⊗
      (nerve (SingleObj G) ⊗ nerve (SingleObj G)) : SSet) _⦋0⦌) (m : (nerve (SingleObj G)) _⦋0⦌) :
    element (A.unitor.component m) * element (A.associator.component x) = 1 := by
  obtain ⟨t, β, l, _⟩ := A
  rename_i k
  obtain rfl : t = _ := h
  have e (y) : element (β.component y) = element (β.component x) :=
    congrArg (fun v => element (β.component v)) (Subsingleton.elim (α := _ × (_ × _)) y x)
  let y : (nerve (SingleObj G) ⊗ (nerve (SingleObj G) ⊗ nerve (SingleObj G)) : SSet) _⦋0⦌ :=
    (m, (const (mulData G).unit : nerve (SingleObj G) ⟶ _).app _ m, m)
  have p : element (.id m) * element (l.component m) * element (β.component y) =
      element ((mulData G).rightUnitor.component m) * element (.id m) :=
    (triangle_nerve_iff rfl (homEquiv_mapEdge (mulFunctor G) (.id m) (l.component m))
      (homEquiv_mapEdge (mulFunctor G) ((mulData G).rightUnitor.component m) (.id m))).1
        (k.triangle m m)
  have i : element (.id m) = (1 : G) := nerve.homEquiv_id m
  have r : element ((mulData G).rightUnitor.component m) = (1 : G) :=
    homEquiv_rightHomotopy (scalarRight 1) m
  rw [i, r, e y] at p
  simpa using p

end Group

section Order

variable {P : Type u} [PartialOrder P]

/-- Monoidal data on the nerve of a partial order make it a monoid. -/
theorem tensor_order (μ : MonoidalData (nerve P)) :
    (∀ x y z : (nerve P) _⦋0⦌, μ.tensor.app (op ⦋0⦌) (μ.tensor.app _ (x, y), z) =
      μ.tensor.app _ (x, μ.tensor.app _ (y, z))) ∧
    (∀ x : (nerve P) _⦋0⦌, μ.tensor.app (op ⦋0⦌) (μ.unit, x) = x) ∧
      ∀ x : (nerve P) _⦋0⦌, μ.tensor.app (op ⦋0⦌) (x, μ.unit) = x :=
  ⟨fun x y z => eq_of_invStruct (μ.invertible.1 (x, y, z)),
    fun x => (congrArg (fun v => μ.tensor.app (op ⦋0⦌) (v, x)) (const_app_zero μ.unit x)).symm.trans
      (eq_of_invStruct (μ.invertible.2.1 x)),
    fun x => (congrArg (fun v => μ.tensor.app (op ⦋0⦌) (x, v)) (const_app_zero μ.unit x)).symm.trans
      (eq_of_invStruct (μ.invertible.2.2 x))⟩

/-- A left action on the nerve of a partial order is an action of the monoid. -/
theorem act_order {C : SSet.{u}} {μ : MonoidalData C} (A : μ.LeftAction (nerve P)) :
    (∀ (x y : C _⦋0⦌) (m : (nerve P) _⦋0⦌), A.act.app (op ⦋0⦌) (μ.tensor.app _ (x, y), m) =
      A.act.app _ (x, A.act.app _ (y, m))) ∧
      ∀ m : (nerve P) _⦋0⦌, A.act.app (op ⦋0⦌) (μ.unit, m) = m :=
  ⟨fun x y m => eq_of_invStruct (A.invertible.1 (x, y, m)),
    fun m => (congrArg (fun v => A.act.app (op ⦋0⦌) (v, m)) (const_app_zero μ.unit m)).symm.trans
      (eq_of_invStruct (A.invertible.2 m))⟩

end Order

section LinearFunctors

open MonoidalClosed Limits functorComparisons

/-- A vertex lies in a full simplicial subset iff it satisfies the predicate. -/
theorem mem_fullSubcomplex {X : SSet.{u}} {S : X _⦋0⦌ → Prop} {x : X _⦋0⦌} :
    x ∈ (fullSubcomplex X S).obj (op ⦋0⦌) ↔ S x := by
  refine ⟨fun h => by simpa using h (𝟙 _), fun h f => ?_⟩
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  simpa using h

variable {C M M' : SSet.{u}}

section Vertex

variable {a : C ⊗ M ⟶ M} {a' : C ⊗ M' ⟶ M'} (F : M ⟶ M') (H : Homotopy (a ≫ F) (C ◁ F ≫ a'))

/-- The functor of the pair `(F, H)` is `F`. -/
theorem functor_mk : functorComparisons.functor (mk F H) = F := by
  have h : (pullback.snd _ _ : functorComparisons a a' ⟶ _).app _ (mk F H) =
      SSet.yonedaEquiv (curry (fst M Δ[0] ≫ F)) := by
    change SSet.yonedaEquiv (pullback.lift _ _ (mk_condition F H) ≫ pullback.snd _ _) = _
    rw [pullback.lift_snd]
  rw [functorComparisons.functor, h, homOfVertex, Equiv.symm_apply_apply, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- The comparison of the pair `(F, H)` is `H`. -/
theorem edge_comparison_mk : (comparison (mk F H)).edge = SSet.yonedaEquiv (curry H.h) := by
  have h : (pullback.fst _ _ : functorComparisons a a' ⟶ _).app _ (mk F H) =
      SSet.yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ curry H.h)) := by
    change SSet.yonedaEquiv (pullback.lift _ _ (mk_condition F H) ≫ pullback.fst _ _) = _
    rw [pullback.lift_fst]
  change SSet.yonedaEquiv (homOfVertex ((pullback.fst _ _ :
    functorComparisons a a' ⟶ _).app _ _)) = _
  rw [h, homOfVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

end Vertex

variable {μ : MonoidalData C} {P : (M ⟶ M') → Prop}

/-- The pair of `F` and a comparison `H` is an oplax linear functor iff `H` respects associativity
and units. -/
theorem exists_oplaxLinearFunctors_iff (A : μ.LeftAction M) (A' : μ.LeftAction M') (F : M ⟶ M')
    (H : Homotopy (A.act ≫ F) (C ◁ F ≫ A'.act)) :
    (∃ x : (oplaxLinearFunctors A.act A'.act) _⦋0⦌, x.1 = mk F H) ↔
      IsLinear A.associator A.unitor A'.associator A'.unitor H := by
  have key (G : M ⟶ M') (hG : G = F) :
      (∃ η : Homotopy (A.act ≫ G) (C ◁ G ≫ A'.act), SSet.yonedaEquiv (curry η.h) =
        SSet.yonedaEquiv (curry H.h) ∧ IsLinear A.associator A.unitor A'.associator A'.unitor η) ↔
        IsLinear A.associator A.unitor A'.associator A'.unitor H := by
    subst hG
    refine ⟨fun ⟨η, h, hη⟩ => ?_, fun h => ⟨H, rfl, h⟩⟩
    have : η = H := by
      have := curry_injective (SSet.yonedaEquiv.injective h)
      cases η
      cases H
      congr
    exact this ▸ hη
  refine ⟨fun ⟨x, hx⟩ => ?_, fun h => ⟨⟨mk F H, mem_fullSubcomplex.2 ?_⟩, rfl⟩⟩
  · have h := mem_fullSubcomplex.1 x.2
    rw [hx, edge_comparison_mk] at h
    exact (key _ (functor_mk F H)).1 h
  · rw [edge_comparison_mk]
    exact (key _ (functor_mk F H)).2 h

/-- The pair of `F` and a comparison `H` is a linear functor iff `F` has the property `P` and `H` is
invertible and respects associativity and units. -/
theorem exists_mem_linearFunctors_iff (A : μ.LeftAction M) (A' : μ.LeftAction M') (F : M ⟶ M')
    (H : Homotopy (A.act ≫ F) (C ◁ F ≫ A'.act)) :
    (∃ x ∈ (linearFunctors P A.act A'.act).obj (op ⦋0⦌), x.1 = mk F H) ↔
      P F ∧ Nonempty (comparison (mk F H)).InvStruct ∧
        IsLinear A.associator A.unitor A'.associator A'.unitor H := by
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨hF, hI, h⟩ => ?_⟩
  · obtain ⟨hF, hI⟩ := mem_fullSubcomplex.1 hx
    rw [oplaxLinearFunctors.functor, e, functor_mk] at hF
    exact ⟨hF, e ▸ hI, (exists_oplaxLinearFunctors_iff A A' F H).1 ⟨x, e⟩⟩
  · obtain ⟨⟨x, hx⟩, e⟩ := (exists_oplaxLinearFunctors_iff A A' F H).2 h
    obtain rfl : x = mk F H := e
    exact ⟨⟨_, hx⟩, mem_fullSubcomplex.2 ⟨(congrArg P (functor_mk F H)).mpr hF, hI⟩, rfl⟩

section Identity

/-- The constant comparison of an action with itself. -/
noncomputable def constComparison (a : C ⊗ M ⟶ M) : Homotopy (a ≫ 𝟙 M) (C ◁ 𝟙 M ≫ a) where
  h := fst _ _ ≫ a
  h₀ := rfl
  h₁ := by
    change _ = C ◁ 𝟙 M ≫ a
    rw [whiskerLeft_id, Category.id_comp]
    rfl
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim

/-- The constant comparison respects associativity and units. -/
theorem isLinear_constComparison (A : μ.LeftAction M) :
    IsLinear A.associator A.unitor A.associator A.unitor (constComparison A.act) := by
  have e (p : (C ⊗ M) _⦋0⦌) : (constComparison A.act).component p = Edge.id (A.act.app _ p) :=
    Edge.ext (edge_component_of_const _ rfl p)
  have h₁ (p : (C ⊗ M) _⦋0⦌) : edgeClass ((constComparison A.act).component p) = 𝟙 _ :=
    (congrArg edgeClass (e p)).trans (Truncated.HomotopyCategory.homMk_id _)
  have h₂ (x : C _⦋0⦌) (p : (C ⊗ M) _⦋0⦌) :
      mapClass A.act (.id x) ((constComparison A.act).component p) = 𝟙 _ :=
    (congrArg (mapClass A.act (.id x)) (e p)).trans
      ((congrArg Truncated.HomotopyCategory.homMk (Truncated.Edge.map_id _ _)).trans
        (Truncated.HomotopyCategory.homMk_id _))
  refine ⟨fun x y m => ?_, fun m => ?_⟩
  · exact (congrArg (_ ≫ ·) ((congrArg₂ (· ≫ ·) (h₁ (x, A.act.app _ (y, m))) (h₂ x (y, m))).trans
      (Category.id_comp _))).trans ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (h₁ (μ.tensor.app _ (x, y), m)).symm)))
  · exact (congrArg (· ≫ _) (h₁ _)).trans (Category.id_comp _)

/-- The identity functor with the constant comparison is linear, for every action. -/
theorem mk_id_mem_linearFunctors (A : μ.LeftAction M) {P : (M ⟶ M) → Prop} (h : P (𝟙 M)) :
    ∃ x ∈ (linearFunctors P A.act A.act).obj (op ⦋0⦌),
      x.1 = mk (𝟙 M) (constComparison A.act) := by
  refine (exists_mem_linearFunctors_iff A A _ _).2 ⟨h, ⟨(Edge.InvStruct.invStructId
    (SSet.yonedaEquiv (curry (fst (C ⊗ M) Δ[0] ≫ A.act)))).ofEq (Eq.trans ?_
      (edge_comparison_mk _ _).symm)⟩, isLinear_constComparison A⟩
  change ((ihom (C ⊗ M)).obj M).σ 0 _ = SSet.yonedaEquiv (curry (fst _ _ ≫ A.act))
  rw [← stdSimplex.yonedaEquiv_σ_comp, ← curry_natural_left, whiskerLeft_fst_assoc]

end Identity

section Linear

variable {E D K : Type u} [Category.{u} E] [MonoidalCategory E] [Category.{u} D]
  [MonoidalLeftAction E D] [Category.{u} K] [MonoidalLeftAction E K]

/-- The nerve of a linear functor is linear, for the nerves of the actions. -/
theorem mk_nerveMap_mem_linearFunctors (F : D ⥤ K) [F.LeftLinear E]
    {P : (nerve D ⟶ nerve K) → Prop} (h : P (nerveMap F)) :
    ∃ x ∈ (linearFunctors P (nerveAction E D).act (nerveAction E K).act).obj (op ⦋0⦌),
      x.1 = mk (nerveMap F) (homotopyOn (LinearitySanity.nervePair E D)
        (LinearitySanity.linearComparison E D K F) rfl rfl) :=
  have (p : E × D) : IsIso ((LinearitySanity.linearComparison E D K F).app p) :=
    inferInstanceAs (IsIso (Functor.OplaxLeftLinear.δₗ F p.1 p.2))
  have := NatIso.isIso_of_isIso_app (LinearitySanity.linearComparison E D K F)
  (exists_mem_linearFunctors_iff _ _ _ _).2 ⟨h, nonempty_invStruct_of_iso _
    (asIso (LinearitySanity.linearComparison E D K F)) rfl rfl (edge_comparison_mk _ _),
      LinearitySanity.nerveIsLinear_of_linear E D K F⟩

/-- The nerve of an oplax linear functor is oplax linear, for the nerves of the actions. -/
theorem exists_oplaxLinearFunctors_nerveMap (F : D ⥤ K) [F.OplaxLeftLinear E] :
    ∃ x : (oplaxLinearFunctors (nerveAction E D).act (nerveAction E K).act) _⦋0⦌,
      x.1 = mk (nerveMap F) (homotopyOn (LinearitySanity.nervePair E D)
        (LinearitySanity.linearComparison E D K F) rfl rfl) :=
  (exists_oplaxLinearFunctors_iff _ _ _ _).2 (LinearitySanity.nerveIsLinear_of_linear E D K F)

end Linear

section Twist

/-- The constant homotopy between equal maps. -/
noncomputable def constHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) : Homotopy f g where
  h := fst _ _ ≫ f
  h₀ := by simp
  h₁ := by simp [h]
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim

/-- The constant homotopy has invertible components. -/
theorem componentwiseInvertible_constHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) :
    (constHomotopy h).ComponentwiseInvertible := fun x => by
  have e : ((constHomotopy h).component x).edge = Y.σ 0 (f.app _ x) :=
    edge_component_of_const _ rfl x
  subst h
  obtain h : (constHomotopy rfl).component x = Edge.id (f.app _ x) := Edge.ext e
  exact h ▸ ⟨.invStructId _⟩

/-- The point as a monoidal infinity-category. -/
noncomputable def point : MonoidalData (Δ[0] : SSet.{u}) where
  tensor := fst _ _
  unit := stdSimplex.obj₀Equiv.symm 0
  associator := constHomotopy (stdSimplex.isTerminalObj₀.hom_ext _ _)
  leftUnitor := constHomotopy (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rightUnitor := constHomotopy (stdSimplex.isTerminalObj₀.hom_ext _ _)
  invertible := ⟨componentwiseInvertible_constHomotopy _, componentwiseInvertible_constHomotopy _,
    componentwiseInvertible_constHomotopy _⟩

/-- The trivial action of the point. -/
noncomputable def pointAction (M : SSet.{u}) : point.LeftAction M where
  act := snd _ _
  associator := constHomotopy (by simp)
  unitor := constHomotopy (lift_snd _ _)
  invertible := ⟨componentwiseInvertible_constHomotopy _, componentwiseInvertible_constHomotopy _⟩
  coherent := isCoherent_of_const rfl rfl rfl rfl

/-- A natural transformation `α` of the identity functor of `E`, as a comparison of the trivial
action of the point on the nerve with itself. -/
noncomputable def twist {E : Type u} [Category.{u} E] (α : 𝟭 E ⟶ 𝟭 E) :
    Homotopy ((pointAction (nerve E)).act ≫ 𝟙 _) (Δ[0] ◁ 𝟙 _ ≫ (pointAction (nerve E)).act) :=
  NerveAction.homotopyOn (snd Δ[0] (nerve E)) α rfl rfl

/-- If a natural transformation `α` makes the identity functor linear over the point, then `α` is
the identity. -/
theorem eq_id_of_isLinear_twist {E : Type u} [Category.{u} E] (α : 𝟭 E ⟶ 𝟭 E)
    (h : IsLinear (pointAction (nerve E)).associator (pointAction (nerve E)).unitor
      (pointAction (nerve E)).associator (pointAction (nerve E)).unitor (twist α)) : α = 𝟙 _ := by
  ext m
  have he : ((pointAction (nerve E)).unitor.component (nerveEquiv.symm m)).edge =
      (nerve E).σ 0 (nerveEquiv.symm m) :=
    edge_component_of_const (pointAction (nerve E)).unitor rfl (nerveEquiv.symm m)
  have h₂ : (pointAction (nerve E)).unitor.component (nerveEquiv.symm m) =
      Edge.id (X := nerve E) (nerveEquiv.symm m) := Edge.ext he
  have h₃ : ((pointAction (nerve E)).unitor.component (nerveEquiv.symm m)).map (𝟙 (nerve E)) =
      Edge.id (X := nerve E) (nerveEquiv.symm m) := Edge.ext he
  have h₁ : nerve.homEquiv ((twist α).component (stdSimplex.obj₀Equiv.symm 0, nerveEquiv.symm m)) =
      α.app m := (NerveAction.homEquiv_component (snd Δ[0] (nerve E)) α rfl rfl _).trans
    ((Category.id_comp _).trans (Category.comp_id _))
  have := (NerveAction.triangle_nerve_iff h₁
    ((congrArg nerve.homEquiv h₂).trans (nerve.homEquiv_id _))
    ((congrArg nerve.homEquiv h₃).trans (nerve.homEquiv_id _))).1 (h.unit (nerveEquiv.symm m))
  exact (Category.comp_id _).symm.trans this

/-- If the identity functor of `E` with the comparison `α` is oplax linear over the point, then `α`
is the identity: over the point, a comparison adds nothing to a functor. -/
theorem eq_id_of_comparison_eq_twist {E : Type u} [Category.{u} E] (α : 𝟭 E ⟶ 𝟭 E)
    (x : (oplaxLinearFunctors (pointAction (nerve E)).act (pointAction (nerve E)).act) _⦋0⦌)
    (hF : oplaxLinearFunctors.functor x = 𝟙 _)
    (hx : (oplaxLinearFunctors.comparison x).edge = SSet.yonedaEquiv (curry (twist α).h)) :
    α = 𝟙 _ := by
  obtain ⟨η, h, hη⟩ := mem_fullSubcomplex.1 x.2
  replace h := h.trans hx
  change functorComparisons.functor x.1 = 𝟙 _ at hF
  revert η
  rw [hF]
  intro η hη h
  refine eq_id_of_isLinear_twist α ?_
  have : η = twist α := by
    have := curry_injective (SSet.yonedaEquiv.injective h)
    cases η
    cases h' : twist α
    simp only [h'] at this
    congr
  exact this ▸ hη

/-- If the identity functor of `E` with the comparison `α` is linear over the point, then `α` is the
identity: over the point, linearity adds nothing to a functor. -/
theorem eq_id_of_mk_twist_mem {E : Type u} [Category.{u} E] {P : (nerve E ⟶ nerve E) → Prop}
    (α : 𝟭 E ⟶ 𝟭 E) (h : ∃ x ∈ (linearFunctors P (pointAction (nerve E)).act
      (pointAction (nerve E)).act).obj (op ⦋0⦌), x.1 = mk (𝟙 _) (twist α)) : α = 𝟙 _ :=
  eq_id_of_isLinear_twist α ((exists_mem_linearFunctors_iff _ _ _ _).1 h).2.2

end Twist

end LinearFunctors

end AdditionalLemmas.DGCategorySanity
