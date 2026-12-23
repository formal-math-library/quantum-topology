import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitPairing
import Canon.Lemmas.CobordismLow.Equivariant.Target

/-!
# Changing the diagram and the space of the orbits

An equivariant map of diagrams and an equivariant map of spaces give a map of the orbit diagrams.
Precomposition with it is composition of equivariant maps with the first and restriction along
the second, so it is a weak homotopy equivalence as soon as these are.

## Main definitions

* `CobordismLow.PairOrbit.map`: the map of orbit diagrams.

## Main results

* `CobordismLow.PairOrbit.precomp_map_toEquivariant`: precomposition with it.
* `CobordismLow.PairOrbit.isWeakEquivalence_precomp_map`: when it is a weak equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

universe u

namespace CobordismLow.PairOrbit

variable {D : Type} [SmallCategory D] {G : SSet.{u}} [GrpObj G] {F F₁ : D ⥤ SSet.{u}}
  {S S₁ : SSet.{u}} [∀ d, ModObj G (F.obj d)] [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)]
  [∀ d, ModObj G (F₁.obj d)] [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F₁.map f)]
  [ModObj G S] [ModObj G S₁]
  (t : F ⟶ F₁) (v : S ⟶ S₁) [∀ d, IsModHom G (t.app d)] [IsModHom G v]

/-- The map of orbit diagrams given by equivariant maps of the diagrams and of the spaces. -/
def map : diagram G F S ⟶ diagram G F₁ S₁ :=
  desc (fun d => (t.app d ⊗ₘ v) ≫ pairing G F₁ S₁ d)
    (fun d d' f => by
      ext c ⟨x, s⟩
      exact congrArg (fun y => (pairing G F₁ S₁ d').app c (y, v.app c s))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (t.naturality f) c) x))
    fun d c g x s => by
      refine Eq.trans ?_ (pairing_invariant G F₁ S₁ d c g ((t.app d).app c x) (v.app c s))
      exact congrArg₂ (fun y z => (pairing G F₁ S₁ d).app c (y, z))
        (CobordismLow.app_smulApp (t.app d) g x) (CobordismLow.app_smulApp v g s)

/-- The map of orbit diagrams followed by the map of an invariant pairing is the map of the
restricted pairing. -/
theorem map_desc {F' : D ⥤ SSet.{u}} (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    (hinv : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj d).obj c) (s : S.obj c),
      (ι d).app c (smulApp G (F.obj d) g x, smulApp G S g s) = (ι d).app c (x, s))
    (ι₁ : ∀ d, F₁.obj d ⊗ S₁ ⟶ F'.obj d)
    (hι₁ : ∀ (d d' : D) (f : d ⟶ d'), F₁.map f ▷ S₁ ≫ ι₁ d' = ι₁ d ≫ F'.map f)
    (hinv₁ : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F₁.obj d).obj c)
      (s : S₁.obj c),
      (ι₁ d).app c (smulApp G (F₁.obj d) g x, smulApp G S₁ g s) = (ι₁ d).app c (x, s))
    (h : ∀ d, (t.app d ⊗ₘ v) ≫ ι₁ d = ι d) :
    map (G := G) t v ≫ desc ι₁ hι₁ hinv₁ = desc ι hι hinv := by
  refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
  ext z
  induction z using Quot.ind with
  | _ z => exact ConcreteCategory.congr_hom (NatTrans.congr_app (h d) c) z

variable (C : D ⥤ SSet.{u})

omit [ModObj G S] [ModObj G S₁] [IsModHom G v] in
/-- Precomposition of coherent transformations with an equivariant map of diagrams is
equivariant. -/
theorem isModHom_precomp :
    letI := coherentNat.modObj G F C
    letI := coherentNat.modObj G F₁ C
    IsModHom G (coherentNat.precomp t C) := by
  let _ := coherentNat.modObj G F C
  let _ := coherentNat.modObj G F₁ C
  refine (isModHom_iff_smulApp G _ _ _).2 fun c g φ => Subtype.ext
      (funext fun m => funext fun σ => ?_)
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.1 m σ)
    (whiskerRight_actionTwist G Δ[m] (t.app σ.left) (SSet.yonedaEquiv.symm g))).trans
    (Category.assoc _ _ _)))

/-- Precomposition with the map of orbit diagrams is composition with the precomposition of the
diagrams followed by restriction along the map of spaces. -/
theorem precomp_map_toEquivariant :
    letI := coherentNat.modObj G F C
    letI := coherentNat.modObj G F₁ C
    haveI := isModHom_precomp (G := G) t C
    coherentNat.precomp (map (G := G) t v) C ≫ toEquivariant G F S C =
      toEquivariant G F₁ S₁ C ≫ equivariantPostcomp S₁ (coherentNat.precomp t C) ≫
        equivariantHom.precomp (equivariantVertex v) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun ψ => Subtype.ext ?_)
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext s
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  ext c' ⟨x, z, k⟩
  let W := (coherentNat (diagram G F₁ S₁) C).map b ψ
  change (W.1 m σ).app c' (triple ((pairing G F₁ S₁ σ.left).app c' ((t.app σ.left).app c' x,
        v.app c' (S.map (SSet.stdSimplex.objEquiv k).op s))) z k) =
    (W.1 m σ).app c' (triple ((pairing G F₁ S₁ σ.left).app c' ((t.app σ.left).app c' x,
        S₁.map (SSet.stdSimplex.objEquiv k).op (v.app c s))) z k)
  exact congrArg (fun y => (W.1 m σ).app c'
      (triple ((pairing G F₁ S₁ σ.left).app c' ((t.app σ.left).app c' x, y)) z k))
    (NatTrans.naturality_apply v (SSet.stdSimplex.objEquiv k).op s)

variable (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : S₁.obj c),
    Function.Injective fun g : G.obj c => smulApp G S₁ g p)

include hfree

/-- **Precomposition with the map of orbit diagrams is a weak equivalence** when precomposition
with the map of diagrams is one and the map of spaces is one on orbits, for a free action on the
second space. -/
theorem isWeakEquivalence_precomp_map [SSet.KanComplex (orbitSSet G S₁)]
    (hC : ∀ d, SSet.KanComplex (C.obj d))
    (ht : IsWeakEquivalence (coherentNat.precomp t C))
    (hv : IsWeakEquivalence (orbitMap (G := G) v)) :
    IsWeakEquivalence (coherentNat.precomp (map (G := G) t v) C) := by
  let _ := coherentNat.modObj G F C
  let _ := coherentNat.modObj G F₁ C
  have := isModHom_precomp (G := G) t C
  have := Bridge.kanComplex_coherentNat F hC
  have := Bridge.kanComplex_coherentNat F₁ hC
  have := isIso_toEquivariant (G := G) (F := F) (S := S) (C := C)
  have := isIso_toEquivariant (G := G) (F := F₁) (S := S₁) (C := C)
  refine (isWeakEquivalence_of_isIso (toEquivariant G F S C)).of_comp_right ?_
  rw [precomp_map_toEquivariant]
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_equivariantPostcomp hfree _ ht).comp
      (isWeakEquivalence_precomp hfree v hv))

end CobordismLow.PairOrbit
