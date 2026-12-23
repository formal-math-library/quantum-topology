import Canon.CobordismLow.DimensionTwo.Proofs
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Components of a space of field theories and fully dualizable objects

The framed cobordism hypothesis identifies the space of framed theories with values in a
symmetric monoidal `(∞, n)`-category `C` with the space of fully dualizable objects of `C`.  As
`C` is complete, two objects lie in one component exactly when they are equivalent, so on
components evaluation at the point is a bijection onto the classes of fully dualizable objects up
to equivalence.

## Main results

* `CobordismGeneral.Algebras.IsFullyDualizable.of_isEquivalentObj`: full dualizability only
  depends on the equivalence class of an object.
* `CobordismGeneral.Algebras.bijective_evalPointClass`: the bijection in dimension two.
* `CobordismGeneral.Algebras.exists_evalPoint_iff_isFullyDualizable`: the values at the point of
  the two-dimensional framed theories, up to equivalence, are the fully dualizable objects.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace CobordismGeneral.Algebras

section Equivalence

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- An object equivalent to a fully dualizable object is fully dualizable. -/
theorem IsFullyDualizable.of_isEquivalentObj (hC : IsSymmetricMonoidal C)
    {x y : (C.obj (1 : ℕ)).Obj} (hx : IsFullyDualizable C x)
    (hxy : IsEquivalentObj (C.obj (1 : ℕ)) x y) : IsFullyDualizable C y := by
  obtain ⟨D, F, d, hD, hdual, he⟩ := hx
  exact ⟨D, F, d, hD, hdual, IsEquivalentObj.trans_of_isNFoldSegal (hC.1 _) he hxy⟩

/-- A vertex of the space of objects belongs to the space of fully dualizable objects exactly
when it is fully dualizable. -/
theorem mem_core_vertex_iff (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj) :
    x ∈ (fullyDualizableCore C hC).obj (op ⦋0⦌) ↔ IsFullyDualizable C x := by
  have h : ∀ v : ⦋0⦌ ⟶ (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop,
      (C.obj (1 : ℕ)).core.map v.op x = x := fun v => by
    rw [show v = 𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun hx => h (𝟙 _) ▸ hx (𝟙 _), fun hx v => ?_⟩
  exact (h v).symm ▸ hx

/-- Two fully dualizable objects in one component of the space of objects lie in one component of
the space of fully dualizable objects: the latter is a union of components. -/
theorem π₀_mk_fullyDualizableCore_eq (hC : IsSymmetricMonoidalComplete C)
    {a b : (fullyDualizableCore C hC : SSet.{u}) _⦋0⦌}
    (h : (SSet.π₀.mk a.1 : SSet.π₀ (C.obj (1 : ℕ)).core) = SSet.π₀.mk b.1) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := (hC.2 _).2.1 (zeroIndex n)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (C.obj (1 : ℕ)).core h
  have he : e.edge ∈ (fullyDualizableCore C hC).obj (op ⦋1⦌) := by
    intro v
    change IsFullyDualizable C ((C.obj (1 : ℕ)).core.map v.op e.edge)
    have hv : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      generalize hi : v.toOrderHom 0 = i
      fin_cases i
      · exact Or.inl (SimplexCategory.Hom.ext_zero_left _ _ hi)
      · exact Or.inr (SimplexCategory.Hom.ext_zero_left _ _ hi)
    rcases hv with rfl | rfl
    · exact e.src_eq.symm ▸ (mem_core_vertex_iff hC _).1 a.2
    · exact e.tgt_eq.symm ▸ (mem_core_vertex_iff hC _).1 b.2
  exact SSet.π₀.sound
    { edge := ⟨e.edge, he⟩
      src_eq := Subtype.ext e.src_eq
      tgt_eq := Subtype.ext e.tgt_eq }

/-- The components of the space of fully dualizable objects are the classes of fully dualizable
objects up to equivalence. -/
theorem bijective_coreComponentClass (hC : IsSymmetricMonoidalComplete C) :
    Function.Bijective (SSet.π₀.lift
      (fun a : (fullyDualizableCore C hC : SSet.{u}) _⦋0⦌ =>
        (Quot.mk _ ⟨a.1, (mem_core_vertex_iff hC _).1 a.2⟩ :
          Quot fun x y : {x : (C.obj (1 : ℕ)).Obj // IsFullyDualizable C x} =>
            IsEquivalentObj (C.obj (1 : ℕ)) x.1 y.1))
      (fun _ _ e => Quot.sound ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2
        (SSet.π₀.sound (e.map (fullyDualizableCore C hC).ι))))) := by
  refine ⟨fun p q h => ?_, fun c => ?_⟩
  · induction p using SSet.π₀.rec with | mk a => ?_
    induction q using SSet.π₀.rec with | mk b => ?_
    refine π₀_mk_fullyDualizableCore_eq hC
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).1 ?_)
    have h' : (Quot.mk _ ⟨a.1, (mem_core_vertex_iff hC _).1 a.2⟩ :
        Quot fun x y : {x : (C.obj (1 : ℕ)).Obj // IsFullyDualizable C x} =>
          IsEquivalentObj (C.obj (1 : ℕ)) x.1 y.1) =
      Quot.mk _ ⟨b.1, (mem_core_vertex_iff hC _).1 b.2⟩ := h
    exact (((equivalence_isEquivalentObj (hC.1.1 _)).comap Subtype.val).quot_mk_eq_iff
      ⟨a.1, (mem_core_vertex_iff hC _).1 a.2⟩ ⟨b.1, (mem_core_vertex_iff hC _).1 b.2⟩).1 h'
  · induction c using Quot.ind with | _ x => ?_
    exact ⟨SSet.π₀.mk ⟨x.1, (mem_core_vertex_iff hC _).2 x.2⟩, rfl⟩

/-- The vertices in the image of a map that factors through the space of fully dualizable objects
are fully dualizable. -/
theorem isFullyDualizable_of_factors (hC : IsSymmetricMonoidalComplete C) {T : SSet.{u}}
    {f : T ⟶ (C.obj (1 : ℕ)).core} {φ : T ⟶ (fullyDualizableCore C hC : SSet.{u})}
    (hφ : φ ≫ (fullyDualizableCore C hC).ι = f) (Z : T _⦋0⦌) :
    IsFullyDualizable C (f.app (op ⦋0⦌) Z) := by
  subst hφ
  exact (mem_core_vertex_iff hC _).1 (φ.app (op ⦋0⦌) Z).2

/-- A weak equivalence onto the space of fully dualizable objects induces a bijection from
components to classes of fully dualizable objects up to equivalence. -/
theorem bijective_componentClass (hC : IsSymmetricMonoidalComplete C) {T : SSet.{u}}
    {f : T ⟶ (C.obj (1 : ℕ)).core} {φ : T ⟶ (fullyDualizableCore C hC : SSet.{u})}
    (hφ : φ ≫ (fullyDualizableCore C hC).ι = f) (hw : IsWeakEquivalence φ)
    (hf : ∀ Z, IsFullyDualizable C (f.app (op ⦋0⦌) Z)) :
    ∃ b : SSet.π₀ T → Quot fun x y : {x : (C.obj (1 : ℕ)).Obj // IsFullyDualizable C x} =>
        IsEquivalentObj (C.obj (1 : ℕ)) x.1 y.1,
      Function.Bijective b ∧ ∀ Z, b (SSet.π₀.mk Z) = Quot.mk _ ⟨f.app (op ⦋0⦌) Z, hf Z⟩ := by
  subst hφ
  exact ⟨_, (bijective_coreComponentClass hC).comp hw.bijective_mapπ₀, fun Z => rfl⟩

/-- If on components a map is a bijection onto the classes of fully dualizable objects, every
fully dualizable object is equivalent to a vertex in its image. -/
theorem exists_isEquivalentObj_of_componentClass (hC : IsSymmetricMonoidal C) {T : SSet.{u}}
    {f : T ⟶ (C.obj (1 : ℕ)).core} {hf : ∀ Z, IsFullyDualizable C (f.app (op ⦋0⦌) Z)}
    {b : SSet.π₀ T → Quot fun x y : {x : (C.obj (1 : ℕ)).Obj // IsFullyDualizable C x} =>
      IsEquivalentObj (C.obj (1 : ℕ)) x.1 y.1}
    (hb : Function.Surjective b)
    (hmk : ∀ Z, b (SSet.π₀.mk Z) = Quot.mk _ ⟨f.app (op ⦋0⦌) Z, hf Z⟩)
    {x : (C.obj (1 : ℕ)).Obj} (hx : IsFullyDualizable C x) :
    ∃ Z, IsEquivalentObj (C.obj (1 : ℕ)) (f.app (op ⦋0⦌) Z) x := by
  obtain ⟨p, hp⟩ := hb (Quot.mk _ ⟨x, hx⟩)
  induction p using SSet.π₀.rec with | mk Z => ?_
  exact ⟨Z, (((equivalence_isEquivalentObj (hC.1 _)).comap Subtype.val).quot_mk_eq_iff _ _).1
    ((hmk Z).symm.trans hp)⟩

end Equivalence

section DimensionTwo

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- The value at the point of a two-dimensional framed theory is fully dualizable. -/
theorem isFullyDualizable_evalPoint
    (Z : (symmMonoidalFun (PBordFrGamma 2 2) C).core _⦋0⦌) :
    IsFullyDualizable C ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) := by
  obtain ⟨φ, hφ, -⟩ :=
    (CobordismLow.cobordism_hypothesis_framed_dimension_two_proved C hC).1.2
  exact isFullyDualizable_of_factors hC hφ Z

/-- Evaluation at the framed point induces a bijection from the components of the space of
two-dimensional framed theories with values in `C` onto the classes of fully dualizable objects
of `C` up to equivalence. -/
theorem bijective_evalPointClass :
    ∃ b : SSet.π₀ (symmMonoidalFun (PBordFrGamma 2 2) C).core →
        Quot fun x y : {x : (C.obj (1 : ℕ)).Obj // IsFullyDualizable C x} =>
          IsEquivalentObj (C.obj (1 : ℕ)) x.1 y.1,
      Function.Bijective b ∧ ∀ Z, b (SSet.π₀.mk Z) =
        Quot.mk _ ⟨(PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z,
          isFullyDualizable_evalPoint C hC Z⟩ := by
  obtain ⟨φ, hφ, hw⟩ :=
    (CobordismLow.cobordism_hypothesis_framed_dimension_two_proved C hC).1.2
  exact bijective_componentClass hC hφ hw (isFullyDualizable_evalPoint C hC)

include hC in
/-- An object is, up to equivalence, the value at the point of a two-dimensional framed theory
exactly when it is fully dualizable. -/
theorem exists_evalPoint_iff_isFullyDualizable (x : (C.obj (1 : ℕ)).Obj) :
    (∃ Z, IsEquivalentObj (C.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) x) ↔
      IsFullyDualizable C x := by
  refine ⟨fun ⟨Z, hZ⟩ =>
    IsFullyDualizable.of_isEquivalentObj hC.1 (isFullyDualizable_evalPoint C hC Z) hZ,
    fun hx => ?_⟩
  obtain ⟨b, hb, hmk⟩ := bijective_evalPointClass C hC
  exact exists_isEquivalentObj_of_componentClass hC.1 hb.2 hmk hx

end DimensionTwo

end CobordismGeneral.Algebras
