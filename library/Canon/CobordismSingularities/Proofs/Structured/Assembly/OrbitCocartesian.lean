import Canon.CobordismLow.Structured.Proofs.Frames.OrbitsOverLocal
import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitFunctoriality
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.OrbitPushout
import Canon.CobordismSingularities.Proofs.Assembly.Squares
import Canon.CobordismSingularities.Proofs.Structured.Assembly.ForgetFrames

/-!
# Orbit diagrams keep equivalences and cocartesian squares

Let a simplicial group act on diagrams and freely on a simplicial set.  The coherent
transformations out of the diagrams of orbits are the equivariant maps into those out of the
diagrams, and equivariant maps out of a free simplicial set keep weak equivalences of Kan
complexes.  So the orbit diagram of an equivariant equivalence for a target is again one.  A
square with a monomorphism on the left is cocartesian when the map out of its pushout is an
equivalence, and orbits keep pushouts and monomorphisms, so the orbits of an equivariant
cocartesian square of this kind form one.

## Main results

* `CobordismSingularities.isEquivFor_pairOrbitMap`: equivalences are kept.
* `CobordismSingularities.mono_pairOrbitMap`: monomorphisms are kept.
* `CobordismSingularities.isCocartesianFor_pairOrbit`: cocartesian squares are kept.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow
  CobordismLow.Local
open CobordismProgram.Oriented (pushoutModObj isModHom_pushoutModObj isModHom_pushout_map
  exists_of_isPushout isPushout_orbits)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {G S : SSet.{0}} [GrpObj G]
  [ModObj G S] [IsModHom G (𝟙 S)]

/-- Restriction along the identity is the identity. -/
theorem precomp_equivariantVertex_id {Y : SSet.{0}} [ModObj G Y] :
    equivariantHom.precomp (Y := Y) (equivariantVertex (G := G) (𝟙 S)) = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun a => ?_)
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext s
  rfl

variable {A B V D : Diagram N} [∀ d, ModObj G (A.obj d)] [∀ d, ModObj G (B.obj d)]
  [∀ d, ModObj G (V.obj d)] [∀ d, ModObj G (D.obj d)]
  [∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G (A.map f)]
  [∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G (B.map f)]
  [∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G (V.map f)]
  [∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G (D.map f)]

/-- Restriction along the orbits of a map is composition with restriction along the map. -/
theorem precomp_pairOrbitMap (t : A ⟶ B) [∀ d, IsModHom G (t.app d)] :
    letI := coherentNat.modObj G A (Functor.uncurry.obj C)
    letI := coherentNat.modObj G B (Functor.uncurry.obj C)
    haveI := PairOrbit.isModHom_precomp (G := G) t (Functor.uncurry.obj C)
    coherentNat.precomp (PairOrbit.map (G := G) t (𝟙 S)) (Functor.uncurry.obj C) ≫
        PairOrbit.toEquivariant G A S (Functor.uncurry.obj C) =
      PairOrbit.toEquivariant G B S (Functor.uncurry.obj C) ≫
        equivariantPostcomp S (coherentNat.precomp t (Functor.uncurry.obj C)) := by
  let _ := coherentNat.modObj G A (Functor.uncurry.obj C)
  let _ := coherentNat.modObj G B (Functor.uncurry.obj C)
  rw [PairOrbit.precomp_map_toEquivariant, precomp_equivariantVertex_id, Category.comp_id]

/-- Maps of orbits of a commutative square of diagrams form a commutative square. -/
theorem pairOrbitMap_comm {t : A ⟶ B} {l : A ⟶ V} {r : B ⟶ D} {b : V ⟶ D}
    [∀ d, IsModHom G (t.app d)] [∀ d, IsModHom G (l.app d)] [∀ d, IsModHom G (r.app d)]
    [∀ d, IsModHom G (b.app d)] (w : t ≫ r = l ≫ b) :
    PairOrbit.map (G := G) t (𝟙 S) ≫ PairOrbit.map (G := G) r (𝟙 S) =
      PairOrbit.map (G := G) l (𝟙 S) ≫ PairOrbit.map (G := G) b (𝟙 S) := by
  refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
  ext z
  induction z using Quot.ind with
  | _ z => exact congrArg (fun φ : A ⟶ D => Quot.mk _ ((φ.app d).app c z.1, z.2)) w

omit [∀ d, ModObj G (B.obj d)] [∀ d, ModObj G (D.obj d)]
  [∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G (B.map f)]
  [∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G (D.map f)] in
/-- Maps of orbits of monomorphisms of diagrams are monomorphisms. -/
theorem mono_pairOrbitMap (l : A ⟶ V) [∀ d, IsModHom G (l.app d)] [Mono l] :
    Mono (PairOrbit.map (G := G) l (𝟙 S)) := by
  have : ∀ d c, Mono (((PairOrbit.map (G := G) l (𝟙 S)).app d).app c) := fun d c => by
    refine (mono_iff_injective _).2 fun z w h => ?_
    have hl : Function.Injective ((l.app d).app c) := (mono_iff_injective _).1 inferInstance
    obtain ⟨⟨x, s⟩, rfl⟩ := Quot.exists_rep z
    obtain ⟨⟨y, s'⟩, rfl⟩ := Quot.exists_rep w
    replace h : Quot.mk (PairOrbit.Rel G V S d c) ((l.app d).app c x, s) =
        Quot.mk _ ((l.app d).app c y, s') := h
    obtain ⟨g, hg⟩ := PairOrbit.rel_of_mk_eq h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hg
    exact Quot.sound ⟨g, Prod.ext (hl (h₁.trans (CobordismLow.app_smulApp (l.app d) g x).symm)) h₂⟩
  have : ∀ d, Mono ((PairOrbit.map (G := G) l (𝟙 S)).app d) := fun d => NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- A map is an equivalence for a target exactly when restriction of coherent transformations
along it is a weak equivalence. -/
theorem isEquivFor_iff_coherentNat (hC : IsTarget C) (f : A ⟶ B) :
    IsEquivFor C f ↔ IsWeakEquivalence (coherentNat.precomp f (Functor.uncurry.obj C)) := by
  have := Bridge.kanComplex_coherentNat A hC.kan
  have := Bridge.kanComplex_coherentNat B hC.kan
  let Z := Functor.uncurry.obj C
  have e := Bridge.precomp_coherentNatIso f Z
  refine (Bridge.isWeakEquivalence_iff _).trans ⟨fun h => ?_, fun h => ?_⟩
  · refine (isWeakEquivalence_of_isIso (Bridge.coherentNatIso A Z).hom).of_comp_right ?_
    rw [e]
    exact (isWeakEquivalence_of_isIso _).comp h
  · refine (isWeakEquivalence_of_isIso (Bridge.coherentNatIso B Z).hom).of_comp_left ?_
    rw [← e]
    exact h.comp (isWeakEquivalence_of_isIso _)

variable (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : S.obj c),
  Function.Injective fun g : G.obj c => smulApp G S g p) (hC : IsTarget C)

include hfree hC

/-- **Equivalences are kept by orbit diagrams.** -/
theorem isEquivFor_pairOrbitMap (t : A ⟶ B) [∀ d, IsModHom G (t.app d)] (h : IsEquivFor C t) :
    IsEquivFor C (PairOrbit.map (G := G) t (𝟙 S)) := by
  let Z := Functor.uncurry.obj C
  let _ := coherentNat.modObj G A Z
  let _ := coherentNat.modObj G B Z
  have := PairOrbit.isModHom_precomp (G := G) t Z
  have := Bridge.kanComplex_coherentNat A hC.kan
  have := Bridge.kanComplex_coherentNat B hC.kan
  have := PairOrbit.isIso_toEquivariant (G := G) (F := A) (S := S) (C := Z)
  have := PairOrbit.isIso_toEquivariant (G := G) (F := B) (S := S) (C := Z)
  refine (isEquivFor_iff_coherentNat hC _).2 ?_
  refine (isWeakEquivalence_of_isIso (PairOrbit.toEquivariant G A S Z)).of_comp_right ?_
  rw [precomp_pairOrbitMap]
  exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_equivariantPostcomp hfree _
    ((isEquivFor_iff_coherentNat hC t).1 h))

/-- **Cocartesian squares are kept by orbit diagrams**, when the left side is a monomorphism. -/
theorem isCocartesianFor_pairOrbit (t : A ⟶ B) (l : A ⟶ V) (r : B ⟶ D) (b : V ⟶ D)
    [∀ d, IsModHom G (t.app d)] [∀ d, IsModHom G (l.app d)] [∀ d, IsModHom G (r.app d)]
    [∀ d, IsModHom G (b.app d)] [Mono l] (w : t ≫ r = l ≫ b) (h : IsCocartesianFor C t l r b) :
    IsCocartesianFor C (PairOrbit.map (G := G) t (𝟙 S)) (PairOrbit.map (G := G) l (𝟙 S))
      (PairOrbit.map (G := G) r (𝟙 S)) (PairOrbit.map (G := G) b (𝟙 S)) := by
  have sq : IsPushout t l (pushout.inl t l) (pushout.inr t l) := IsPushout.of_hasPushout t l
  let _ := pushoutModObj G sq
  have : ∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G ((pushout t l).map f) :=
    fun _ _ f => isModHom_pushout_map G sq f
  have : ∀ d, IsModHom G ((pushout.inl t l).app d) := fun d => (isModHom_pushoutModObj G sq d).1
  have : ∀ d, IsModHom G ((pushout.inr t l).app d) := fun d => (isModHom_pushoutModObj G sq d).2
  let g : pushout t l ⟶ D := pushout.desc r b w
  have hr : pushout.inl t l ≫ g = r := pushout.inl_desc r b w
  have hb : pushout.inr t l ≫ g = b := pushout.inr_desc r b w
  have : ∀ d, IsModHom G (g.app d) := fun d => (isModHom_iff_smulApp G _ _ _).2 fun c a z => by
    rcases exists_of_isPushout sq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [← CobordismLow.app_smulApp ((pushout.inl t l).app d)]
      change ((pushout.inl t l ≫ g).app d).app c _ =
        smulApp G (D.obj d) a (((pushout.inl t l ≫ g).app d).app c x)
      rw [hr]
      exact CobordismLow.app_smulApp (r.app d) a x
    · rw [← CobordismLow.app_smulApp ((pushout.inr t l).app d)]
      change ((pushout.inr t l ≫ g).app d).app c _ =
        smulApp G (D.obj d) a (((pushout.inr t l ≫ g).app d).app c y)
      rw [hb]
      exact CobordismLow.app_smulApp (b.app d) a y
  have := mono_pairOrbitMap (G := G) (S := S) l
  have e := isEquivFor_pairOrbitMap hfree hC g
    ((isCocartesianFor_iff_isEquivFor_gap hC sq g hr hb).1 h)
  refine (isCocartesianFor_iff_isEquivFor_gap hC (isPushout_orbits G S sq)
    (PairOrbit.map (G := G) g (𝟙 S)) ?_ ?_).2 e
  all_goals
    refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
    ext z
    induction z using Quot.ind with
    | _ z => ?_
  · exact congrArg (fun φ : B ⟶ D => Quot.mk (PairOrbit.Rel G D S d c)
      ((φ.app d).app c z.1, z.2)) hr
  · exact congrArg (fun φ : V ⟶ D => Quot.mk (PairOrbit.Rel G D S d c)
      ((φ.app d).app c z.1, z.2)) hb

end CobordismSingularities

end
