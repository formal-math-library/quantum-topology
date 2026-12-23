import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.ComponentPairs
import Canon.Lemmas.CobordismLow.Equivariant.StableSubcomplex
import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitFunctoriality
import Canon.Lemmas.CobordismLow.Equivariant.Target
import Canon.Lemmas.HigherCat.EquivariantEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power

/-!
# Equivariant maps into chosen components

When a simplicial group acts freely on `P` and an equivariant map of Kan complexes is a weak
equivalence onto chosen components of its target, composition with it is a weak equivalence of
the equivariant maps out of `P` onto those whose values at the vertices of `P` all lie in these
components.  For bordisms with a structure this passes an evaluation from the framed theories to
those with the structure, as the components are chosen frame by frame.

## Main definitions

* `CobordismProgram.Oriented.valueAt p`: the value of an equivariant map at a vertex.
* `CobordismProgram.Oriented.valueClasses W`: the maps with all values in `W`.

## Main results

* `CobordismProgram.Oriented.liftsTo_equivariantPostcomp`: composition keeps the property.
* `CobordismProgram.Oriented.liftsTo_precomp_orbits`: the form for theories on orbits.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow (equivariantPostcomp IsStable)
open CobordismProgram.Noncompact (LiftsTo)
open Canon (componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismProgram.Oriented

section Space

variable {G P Y Y' : SSet.{0}} [GrpObj G] [ModObj G P] [ModObj G Y] [ModObj G Y']

/-- The value of the equivariant maps at a vertex of the source. -/
def valueAt (p : P _⦋0⦌) : (equivariantHom G P Y).toSSet ⟶ Y where
  app n := ↾fun a ↦ a.1.app n (𝟙 n) (P.map (n.unop.const ⦋0⦌ 0).op p)
  naturality n m θ := by
    ext a
    show a.1.app m (θ ≫ 𝟙 m) (P.map (m.unop.const ⦋0⦌ 0).op p) = _
    have hk : (m.unop.const ⦋0⦌ 0).op = (n.unop.const ⦋0⦌ 0).op ≫ θ :=
      congrArg Quiver.Hom.op (Subsingleton.elim _ _)
    rw [Category.comp_id, hk, Functor.map_comp_apply]
    exact ihom_app_map_id a.1 θ _

variable (G P) in
/-- The classes of equivariant maps all of whose values at vertices are in chosen components. -/
def valueClasses (W : Set (SSet.π₀ Y)) : Set (SSet.π₀ (equivariantHom G P Y).toSSet) :=
  {q | ∀ p, SSet.mapπ₀ (valueAt p) q ∈ W}

variable (G P) in
/-- A map is in these classes when its values are in the components. -/
theorem mk_mem_valueClasses {W : Set (SSet.π₀ Y)} (a : (equivariantHom G P Y).toSSet _⦋0⦌) :
    SSet.π₀.mk a ∈ valueClasses G P W ↔ ∀ p, SSet.π₀.mk ((valueAt p).app (op ⦋0⦌) a) ∈ W := by
  simp [valueClasses, SSet.mapπ₀_mk]

/-- A value of a simplex of equivariant maps at a vertex of a simplex is a value at a vertex. -/
theorem map_app_eq_valueAt {n c : SimplexCategoryᵒᵖ} (a : (equivariantHom G P Y).toSSet.obj n)
    (b : n ⟶ c) (p : P.obj c) (v : c ⟶ op ⦋0⦌) :
    Y.map v (a.1.app c b p) =
      (valueAt (P.map v p)).app (op ⦋0⦌) ((equivariantHom G P Y).toSSet.map (b ≫ v) a) := by
  refine (ihom_app_map a.1 b v p).symm.trans ?_
  show a.1.app _ (b ≫ v) (P.map v p) = a.1.app _ ((b ≫ v) ≫ 𝟙 _) (P.map _ (P.map v p))
  rw [Category.comp_id, show ((op ⦋0⦌).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]

/-- Components carried to one another by the vertices of the group give a stable subcomplex. -/
theorem isStable_componentsSubcomplex {W : Set (SSet.π₀ Y)}
    (hW : ∀ (g : G _⦋0⦌) (y : Y _⦋0⦌), SSet.π₀.mk y ∈ W → SSet.π₀.mk (smulApp G Y g y) ∈ W) :
    IsStable G (componentsSubcomplex Y W) := fun c g y hy i ↦ by
  rw [map_smulApp]
  exact hW _ _ (hy i)

/-- The components hit by an equivariant weak equivalence are carried to one another. -/
theorem smulApp_mem_of_liftsTo {W : Set (SSet.π₀ Y')} {f : Y ⟶ Y'} [IsModHom G f]
    (hf : LiftsTo W f) (g : G _⦋0⦌) (y : Y' _⦋0⦌) (hy : SSet.π₀.mk y ∈ W) :
    SSet.π₀.mk (smulApp G Y' g y) ∈ W := by
  obtain ⟨h, hw⟩ := hf
  let z : (componentsSubcomplex Y' W : SSet.{0}) _⦋0⦌ := ⟨y, fun i ↦ by
    rw [show (SimplexCategory.const ⦋0⦌ (op ⦋0⦌).unop i).op = 𝟙 (op ⦋0⦌) from
      congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]
    exact hy⟩
  obtain ⟨q, hq⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective q
  rw [SSet.mapπ₀_mk] at hq
  have hxy := congrArg (SSet.mapπ₀ (componentsSubcomplex Y' W).ι) hq
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hxy
  let ρ : Y' ⟶ Y' :=
    { app := fun c ↦ ↾fun u ↦ smulApp G Y' (G.map (c.unop.const ⦋0⦌ 0).op g) u
      naturality := fun c d θ ↦ by
        ext u
        have hk : (d.unop.const ⦋0⦌ 0).op = (c.unop.const ⦋0⦌ 0).op ≫ θ :=
          congrArg Quiver.Hom.op (Subsingleton.elim _ _)
        show smulApp G Y' (G.map (d.unop.const ⦋0⦌ 0).op g) (Y'.map θ u) = _
        rw [hk, Functor.map_comp_apply]
        exact (map_smulApp G Y' θ _ u).symm }
  have hρ : ∀ u : Y' _⦋0⦌, ρ.app (op ⦋0⦌) u = smulApp G Y' g u := fun u ↦ by
    show smulApp G Y' (G.map _ g) u = _
    rw [show ((op ⦋0⦌).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
      congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]
  have he : SSet.π₀.mk (smulApp G Y' g (f.app (op ⦋0⦌) x)) = SSet.π₀.mk (smulApp G Y' g y) := by
    rw [← hρ, ← hρ, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
    exact congrArg (SSet.mapπ₀ ρ) hxy
  rw [← he, ← CobordismLow.app_smulApp f g x]
  exact h _

variable [SSet.KanComplex Y] [SSet.KanComplex Y']

/-- **Composition with a weak equivalence onto components.** For a free action on `P`, an
equivariant weak equivalence onto the components `W` gives one of the equivariant maps out of `P`
onto those with all values at vertices in `W`. -/
theorem liftsTo_equivariantPostcomp
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c ↦ smulApp G P g p)
    (f : Y ⟶ Y') [IsModHom G f] {W : Set (SSet.π₀ Y')} (hf : LiftsTo W f) :
    LiftsTo (valueClasses G P W) (equivariantPostcomp (G := G) P f) := by
  have hS := isStable_componentsSubcomplex (smulApp_mem_of_liftsTo (G := G) hf)
  let _ := hS.modObj
  obtain ⟨h, hw⟩ := hf
  have : Fibration (componentsSubcomplex Y' W).ι := Canon.fibration_componentsSubcomplex_ι Y' W
  have : SSet.KanComplex (componentsSubcomplex Y' W : SSet.{0}) :=
    isFibrant_of_fibration (componentsSubcomplex Y' W).ι
  let l := componentsLift W f h
  have : IsModHom G l := (isModHom_iff_smulApp G _ _ _).2 fun c g x ↦
    Subtype.ext ((isModHom_iff_smulApp G _ _ f).1 inferInstance c g x)
  have := hS.isModHom_ι
  have h' : ∀ a, SSet.π₀.mk ((equivariantPostcomp (G := G) P f).app (op ⦋0⦌) a) ∈
      valueClasses G P W := fun a ↦ (mk_mem_valueClasses G P _).2 fun p ↦ h _
  refine ⟨h', ?_⟩
  let j : (equivariantHom G P (componentsSubcomplex Y' W : SSet.{0})).toSSet ⟶
      (componentsSubcomplex _ (valueClasses G P W) : SSet.{0}) :=
    componentsLift _ (equivariantPostcomp P (componentsSubcomplex Y' W).ι) fun a ↦
      (mk_mem_valueClasses G P _).2 fun p ↦
        Canon.π₀_mk_mem_of_componentsSubcomplex W ((valueAt p).app (op ⦋0⦌) a)
  have : IsIso j := by
    have : ∀ n, IsIso (j.app n) := fun n ↦ (isIso_iff_bijective _).2
      ⟨fun a b e ↦ Subtype.ext (Functor.HomObj.ext (funext fun c ↦ funext fun b' ↦ by
          ext p
          exact Subtype.ext (congrArg (fun z : (componentsSubcomplex _ (valueClasses G P W) :
            SSet.{0}).obj n ↦ z.1.1.app c b' p) e :))),
        fun ⟨a, ha⟩ ↦ by
          have hmem : ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (p : P.obj c),
              a.1.app c b p ∈ (componentsSubcomplex Y' W).obj c := fun c b p i ↦ by
            rw [map_app_eq_valueAt a b p]
            refine (mk_mem_valueClasses G P _).1 ?_ _
            rw [show b ≫ (SimplexCategory.const ⦋0⦌ c.unop i).op =
              (SimplexCategory.const ⦋0⦌ n.unop (b.unop.toOrderHom i)).op from rfl]
            exact ha _
          refine ⟨⟨{ app := fun c b ↦ ↾fun p ↦ ⟨a.1.app c b p, hmem c b p⟩
                     naturality := fun {c d} θ b ↦ by
                       ext p
                       exact Subtype.ext (ihom_app_map a.1 b θ p) },
            fun c b g p ↦ Subtype.ext (a.2 c b g p)⟩, Subtype.ext (Subtype.ext ?_)⟩
          exact Functor.HomObj.ext (funext fun c ↦ funext fun b ↦ rfl)⟩
    exact NatIso.isIso_of_isIso_app _
  have he : componentsLift (valueClasses G P W) (equivariantPostcomp (G := G) P f) h' =
      equivariantPostcomp P l ≫ j := by
    refine (cancel_mono (componentsSubcomplex _ (valueClasses G P W)).ι).1 ?_
    rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι]
    ext n a
    rfl
  rw [he]
  exact ((Bridge.isWeakEquivalence_iff _).2 (CobordismLow.isWeakEquivalence_equivariantPostcomp
    hfree l ((Bridge.isWeakEquivalence_iff _).1 hw))).comp (.of_isIso j)

end Space

section Orbits

variable {D : Type} [SmallCategory D] {G P : SSet.{0}} [GrpObj G] [ModObj G P]
  [IsModHom G (𝟙 P)] {F F₁ : D ⥤ SSet.{0}} [∀ d, ModObj G (F.obj d)]
  [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)] [∀ d, ModObj G (F₁.obj d)]
  [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F₁.map f)]

/-- **Theories on orbits onto components.** When restriction along an equivariant map of diagrams
is a weak equivalence onto components, so is restriction along its map of orbits, onto the
theories whose restriction at every vertex of `P` lies in these components. -/
theorem liftsTo_precomp_orbits
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c ↦ smulApp G P g p)
    (t : F ⟶ F₁) [∀ d, IsModHom G (t.app d)] (C : D ⥤ SSet.{0})
    (hC : ∀ d, SSet.KanComplex (C.obj d)) {W : Set (SSet.π₀ (coherentNat F C))}
    (ht : LiftsTo W (coherentNat.precomp t C)) :
    letI := coherentNat.modObj G F C
    LiftsTo (SSet.mapπ₀ (CobordismLow.PairOrbit.toEquivariant G F P C) ⁻¹' valueClasses G P W)
      (coherentNat.precomp (CobordismLow.PairOrbit.map (G := G) t (𝟙 P)) C) := by
  let _ := coherentNat.modObj G F C
  let _ := coherentNat.modObj G F₁ C
  have := CobordismLow.PairOrbit.isModHom_precomp (G := G) t C
  have := Bridge.kanComplex_coherentNat F hC
  have := Bridge.kanComplex_coherentNat F₁ hC
  have := Bridge.kanComplex_coherentNat (CobordismLow.PairOrbit.diagram G F P) hC
  have := CobordismLow.PairOrbit.isIso_toEquivariant (G := G) (F := F) (S := P) (C := C)
  have := CobordismLow.PairOrbit.isIso_toEquivariant (G := G) (F := F₁) (S := P) (C := C)
  let e := CobordismLow.PairOrbit.toEquivariant G F P C
  have : SSet.KanComplex (equivariantHom G P (coherentNat F C)).toSSet :=
    isFibrant_of_fibration (inv e)
  have h := (Noncompact.liftsTo_comp_iff (Canon.IsWeakEquivalence.of_isIso
    (CobordismLow.PairOrbit.toEquivariant G F₁ P C)) _).2
      (liftsTo_equivariantPostcomp hfree (coherentNat.precomp t C) ht)
  have he := CobordismLow.PairOrbit.precomp_map_toEquivariant (G := G) t (𝟙 P) C
  rw [show CobordismLow.equivariantVertex (G := G) (𝟙 P) = equivariantHom.idVertex G P from rfl,
    equivariantHom.precomp_idVertex, Category.comp_id] at he
  rw [← he] at h
  have h' := h.postcomp (e := inv e) (.of_isIso _)
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h'
  refine Eq.subst (motive := fun S ↦ LiftsTo S _) ?_ h'
  ext q
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective q
  constructor
  · rintro ⟨q', hq', hq⟩
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective q'
    rw [Set.mem_preimage, ← hq, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
      IsIso.inv_hom_id]
    exact hq'
  · intro hx
    refine ⟨_, hx, ?_⟩
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, IsIso.hom_inv_id]
    rfl

end Orbits

end CobordismProgram.Oriented
