import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Mathlib.CategoryTheory.Localization.StructuredArrow

/-!
# Functors up to equivalence as components of coherent transformations

In the homotopy category of complete n-fold Segal spaces the morphisms from `a` to `b` are the
path components of the homotopy coherent natural transformations from `a` to `b`.  A morphism
acts on the components into a fixed target by precomposition, so it gives the component that it
carries the identity to; a component gives, through the cobar construction of its target, a strict
map followed by the inverse of a levelwise weak equivalence.

## Main definitions

* `HigherFusion.Condensation.hoHomEquiv a b`: the bijection.

## Main results

* `hoHomEquiv_map`, `hoHomEquiv_map_comp`, `hoHomEquiv_comp_map`: the class of a strict map goes
  to the component of that map, and composition with it to precomposition and postcomposition.
* `bijective_Q_map_comp_iff`: composition with a strict map is bijective exactly when
  precomposition is on components.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- A natural transformation, read among the maps into the cobar construction, is followed by
the constant families. -/
theorem coherentNatIso_ofNatTrans {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}} (α : F ⟶ G) :
    (Bridge.coherentNatIso F G).hom.app (op ⦋0⦌) (coherentNat.ofNatTrans α) =
      Canon.mapSpace.ofHom (α ≫ Canon.InjectiveReplacement.unit G) := by
  refine NatTrans.ext (funext fun j => Canon.InjectiveReplacement.hom_ext fun m σ a => ?_)
  refine (Canon.InjectiveReplacement.prism_homEquiv _ σ a).trans ?_
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => ?_
  change (α.app σ.right).app l ((F.map σ.hom).app l ((F.map a).app l z.1.1)) =
    (G.map (a ≫ σ.hom)).app l ((SSet.yonedaEquiv.symm ((α.app j).app l z.1.1)).app l
      (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)))
  rw [← NatTrans.comp_app_apply (F.map a), ← F.map_comp, ← NatTrans.comp_app_apply,
    α.naturality, NatTrans.comp_app_apply]
  exact congrArg ((G.map (a ≫ σ.hom)).app l) ((G.obj j).map_id_apply l _).symm

/-- The levels of a complete n-fold Segal space are Kan complexes. -/
theorem kanComplex_space_obj (a : InftyNCat.{u} n) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (a.obj.obj K) :=
  a.property.2.1 K.unop

/-- A diagram of Kan complexes that receives a levelwise weak equivalence from a complete n-fold
Segal space is one. -/
theorem isCompleteNFoldSegal_of_equivalence {a : InftyNCat.{u} n} {Z : NUpleSimplicialSpace.{u} n}
    (f : a.obj ⟶ Z) (hZ : ∀ K, SSet.KanComplex (Z.obj K))
    (hf : ∀ K, IsWeakEquivalence (f.app K)) : IsCompleteNFoldSegal Z :=
  (isCompleteNFoldSegal_iff_of_levelwise f (kanComplex_space_obj a) hZ hf).1 a.property

/-- The constant families are levelwise weak equivalences. -/
theorem isWeakEquivalence_cobar_unit (Y : NUpleSimplicialSpace.{u} n)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((Canon.InjectiveReplacement.unit Y).app K) :=
  (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y K)

/-- The cobar construction of a complete n-fold Segal space. -/
noncomputable abbrev fibrantObj (b : InftyNCat.{u} n) : InftyNCat.{u} n :=
  ⟨Canon.InjectiveReplacement.obj b.obj,
    isCompleteNFoldSegal_of_equivalence (Canon.InjectiveReplacement.unit b.obj)
      (fun K => (Canon.InjectiveReplacement.isInjectivelyFibrant
        (kanComplex_space_obj b)).kanComplex_obj K)
      (isWeakEquivalence_cobar_unit b.obj)⟩

/-- The map to the cobar construction. -/
noncomputable def toFibrant (b : InftyNCat.{u} n) : b ⟶ fibrantObj b :=
  ObjectProperty.homMk (Canon.InjectiveReplacement.unit b.obj)

/-- The map to the cobar construction is an equivalence. -/
theorem toFibrant_mem (b : InftyNCat.{u} n) :
    levelwiseWeakEquivalences n (toFibrant b) :=
  fun k => isWeakEquivalence_cobar_unit b.obj (op k)

/-- Homotopic strict maps into an injectively fibrant space have one class. -/
theorem Q_map_eq_of_π₀_ofHom_eq {a z : InftyNCat.{u} n}
    (hz : Canon.IsInjectivelyFibrant z.obj) (f g : a ⟶ z)
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom f.hom) = SSet.π₀.mk (Canon.mapSpace.ofHom g.hom)) :
    (levelwiseWeakEquivalences.{u} n).Q.map f = (levelwiseWeakEquivalences.{u} n).Q.map g := by
  obtain ⟨H, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hz h
  let P : NUpleSimplicialSpace.{u} n := z.obj ⋙ ihom Δ[1]
  let c : z.obj ⟶ P :=
    { app := fun K => pathSpace.const (z.obj.obj K)
      naturality := fun _ _ φ => (pathSpace.const_map (z.obj.map φ)).symm }
  let p : InftyNCat.{u} n := ⟨P, isCompleteNFoldSegal_of_equivalence c
    (fun K => by
      have := kanComplex_space_obj z K
      exact kanComplex_pathSpace _)
    fun K => isWeakEquivalence_pathSpace_const _⟩
  let ev : Fin 2 → (p ⟶ z) := fun i => ObjectProperty.homMk
    { app := fun K => pathSpace.ev (z.obj.obj K) i
      naturality := fun _ _ φ => pathSpace.map_ev (z.obj.map φ) i }
  let c' : z ⟶ p := ObjectProperty.homMk c
  have hc : ∀ i, c' ≫ ev i = 𝟙 z := fun i =>
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun K => pathSpace.const_ev _ i))
  have : IsIso ((levelwiseWeakEquivalences.{u} n).Q.map c') :=
    Localization.inverts _ (levelwiseWeakEquivalences.{u} n) c'
      fun k => isWeakEquivalence_pathSpace_const _
  have hev : (levelwiseWeakEquivalences.{u} n).Q.map (ev 0) =
      (levelwiseWeakEquivalences.{u} n).Q.map (ev 1) := by
    rw [← cancel_epi ((levelwiseWeakEquivalences.{u} n).Q.map c'), ← Functor.map_comp,
      ← Functor.map_comp, hc, hc]
  let path : a ⟶ p := ObjectProperty.homMk
    { app := fun K => MonoidalClosed.curry ((β_ _ _).hom ≫ H.app K)
      naturality := fun K K' φ => by
        refine Eq.trans (MonoidalClosed.curry_natural_left _ _).symm
          (Eq.trans ?_ (MonoidalClosed.curry_natural_right _ _))
        rw [BraidedCategory.braiding_naturality_right_assoc, Category.assoc]
        exact congrArg (fun t => MonoidalClosed.curry ((β_ _ _).hom ≫ t)) (H.naturality φ) }
  have hend : ∀ (i : Fin 2) K, pathSpace.incl (a.obj.obj K) i ≫ (β_ _ _).hom ≫ H.app K =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H.app K := fun i K => by
    rw [← Category.assoc]
    refine congrArg (· ≫ H.app K) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pathSpace.incl]
  have hf : path ≫ ev 0 = f := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun K => by
    refine (pathSpace.comp_ev _ _).trans ?_
    refine (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans ?_
    rw [hend, ← h₀ K]
    refine congrArg (· ≫ H.app K) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp))
  have hg : path ≫ ev 1 = g := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun K => by
    refine (pathSpace.comp_ev _ _).trans ?_
    refine (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans ?_
    rw [hend, ← h₁ K]
    refine congrArg (· ≫ H.app K) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp))
  rw [← hf, ← hg, Functor.map_comp, Functor.map_comp, hev]

/-- The components of coherent transformations into `b`, as a contravariant functor. -/
abbrev componentsInto (b : InftyNCat.{u} n) : InftyNCat.{u} n ⥤ (Type u)ᵒᵖ :=
  ObjectProperty.ι _ ⋙ (Bridge.coherentNatFunctor b.obj ⋙ SSet.π₀Functor).rightOp

/-- Precomposition with an equivalence is a bijection of components. -/
theorem componentsInto_inverts (b : InftyNCat.{u} n) :
    (levelwiseWeakEquivalences.{u} n).IsInvertedBy (componentsInto b) := fun a a' f hf => by
  have h : IsIso (SSet.π₀Functor.map (coherentNat.precomp f.hom b.obj)) :=
    (isIso_iff_bijective _).2 (Bridge.isWeakEquivalence_precomp (fun K => hf K.unop)
      (kanComplex_space_obj b)).bijective_mapπ₀
  exact @isIso_op _ _ _ _ _ h

/-- The components of coherent transformations into `b`, on the homotopy category. -/
noncomputable def hoComponentsInto (b : InftyNCat.{u} n) :
    (levelwiseWeakEquivalences.{u} n).Localization ⥤ (Type u)ᵒᵖ :=
  Localization.Construction.lift _ (componentsInto_inverts b)

/-- The action of a morphism on components. -/
noncomputable def hoAct {a a' : InftyNCat.{u} n} (b : InftyNCat.{u} n)
    (m : (levelwiseWeakEquivalences.{u} n).Q.obj a ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj a') :
    SSet.π₀ (coherentNat a'.obj b.obj) → SSet.π₀ (coherentNat a.obj b.obj) :=
  fun x => ((hoComponentsInto b).map m).unop x

/-- The action of a composite. -/
theorem hoAct_comp {a a' a'' : InftyNCat.{u} n} (b : InftyNCat.{u} n)
    (m : (levelwiseWeakEquivalences.{u} n).Q.obj a ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj a')
    (m' : (levelwiseWeakEquivalences.{u} n).Q.obj a' ⟶
      (levelwiseWeakEquivalences.{u} n).Q.obj a'') (x : SSet.π₀ (coherentNat a''.obj b.obj)) :
    hoAct b (m ≫ m') x = hoAct b m (hoAct b m' x) := by
  unfold hoAct
  rw [Functor.map_comp]
  rfl

/-- The action of the identity. -/
theorem hoAct_id {a : InftyNCat.{u} n} (b : InftyNCat.{u} n)
    (x : SSet.π₀ (coherentNat a.obj b.obj)) : hoAct b (𝟙 _) x = x := by
  unfold hoAct
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- A strict map acts by precomposition. -/
theorem hoAct_map {a a' : InftyNCat.{u} n} (b : InftyNCat.{u} n) (f : a ⟶ a')
    (x : SSet.π₀ (coherentNat a'.obj b.obj)) :
    hoAct b ((levelwiseWeakEquivalences.{u} n).Q.map f) x =
      SSet.mapπ₀ (coherentNat.precomp f.hom b.obj) x := by
  have h := (Functor.congr_hom (Localization.Construction.fac (componentsInto b)
    (componentsInto_inverts b)) f).trans ((Category.id_comp _).trans (Category.comp_id _))
  exact congrArg (fun t => t.unop x) h

/-- The inverse of an equivalence acts by the inverse of precomposition. -/
theorem hoAct_inv_eq {a a' : InftyNCat.{u} n} (b : InftyNCat.{u} n) (w : a ⟶ a')
    (hw : levelwiseWeakEquivalences n w) {x : SSet.π₀ (coherentNat a.obj b.obj)}
    {y : SSet.π₀ (coherentNat a'.obj b.obj)}
    (h : SSet.mapπ₀ (coherentNat.precomp w.hom b.obj) y = x) :
    hoAct b (Localization.isoOfHom (levelwiseWeakEquivalences.{u} n).Q
      (levelwiseWeakEquivalences.{u} n) w hw).inv x = y := by
  rw [← h, ← hoAct_map, ← hoAct_comp, ← Localization.isoOfHom_hom
    (levelwiseWeakEquivalences.{u} n).Q (levelwiseWeakEquivalences.{u} n) w hw, Iso.inv_hom_id,
    hoAct_id]

/-- The component of a morphism: what it carries the identity to. -/
noncomputable def toCoherent {a b : InftyNCat.{u} n}
    (m : (levelwiseWeakEquivalences.{u} n).Q.obj a ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj b) :
    SSet.π₀ (coherentNat a.obj b.obj) :=
  hoAct b m (SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 b.obj)))

/-- A component of coherent transformations, as one of maps into the cobar construction, is that
of a strict map. -/
theorem exists_map_fibrantObj {a b : InftyNCat.{u} n} (x : SSet.π₀ (coherentNat a.obj b.obj)) :
    ∃ f : a ⟶ fibrantObj b, SSet.mapπ₀ (Bridge.coherentNatIso a.obj b.obj).hom x =
      SSet.π₀.mk (Canon.mapSpace.ofHom f.hom) := by
  obtain ⟨y, hy⟩ := (SSet.mapπ₀ (Bridge.coherentNatIso a.obj b.obj).hom x).mk_surjective
  obtain ⟨f, rfl⟩ := Canon.mapSpace.ofHom_surjective y
  exact ⟨ObjectProperty.homMk f, hy.symm⟩

/-- The morphism of a component. -/
noncomputable def ofCoherent {a b : InftyNCat.{u} n} (x : SSet.π₀ (coherentNat a.obj b.obj)) :
    (levelwiseWeakEquivalences.{u} n).Q.obj a ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj b :=
  (levelwiseWeakEquivalences.{u} n).Q.map (exists_map_fibrantObj x).choose ≫
    (Localization.isoOfHom (levelwiseWeakEquivalences.{u} n).Q
      (levelwiseWeakEquivalences.{u} n) (toFibrant b) (toFibrant_mem b)).inv

/-- The morphism of a component is that of any strict map in its component. -/
theorem ofCoherent_eq {a b : InftyNCat.{u} n} {x : SSet.π₀ (coherentNat a.obj b.obj)}
    (f : a ⟶ fibrantObj b) (hf : SSet.mapπ₀ (Bridge.coherentNatIso a.obj b.obj).hom x =
      SSet.π₀.mk (Canon.mapSpace.ofHom f.hom)) :
    ofCoherent x = (levelwiseWeakEquivalences.{u} n).Q.map f ≫
      (Localization.isoOfHom (levelwiseWeakEquivalences.{u} n).Q
        (levelwiseWeakEquivalences.{u} n) (toFibrant b) (toFibrant_mem b)).inv := by
  rw [ofCoherent, Q_map_eq_of_π₀_ofHom_eq
    (Canon.InjectiveReplacement.isInjectivelyFibrant (kanComplex_space_obj b))
    (exists_map_fibrantObj x).choose f ((exists_map_fibrantObj x).choose_spec.symm.trans hf)]

/-- Precomposition becomes composition. -/
theorem ofCoherent_precomp {a a' b : InftyNCat.{u} n} (g : a ⟶ a')
    (x : SSet.π₀ (coherentNat a'.obj b.obj)) :
    ofCoherent (SSet.mapπ₀ (coherentNat.precomp g.hom b.obj) x) =
      (levelwiseWeakEquivalences.{u} n).Q.map g ≫ ofCoherent x := by
  obtain ⟨f, hf⟩ := exists_map_fibrantObj x
  rw [ofCoherent_eq f hf, ofCoherent_eq (g ≫ f) ?_, Functor.map_comp, Category.assoc]
  rw [← SSet.mapπ₀_comp_apply, Bridge.precomp_coherentNatIso, SSet.mapπ₀_comp_apply, hf]
  exact (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (Canon.mapSpace.precomp_ofHom _ _))

/-- The identity component gives the identity morphism. -/
theorem ofCoherent_id (b : InftyNCat.{u} n) :
    ofCoherent (SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 b.obj))) = 𝟙 _ := by
  rw [ofCoherent_eq (toFibrant b) ?_, ← Localization.isoOfHom_hom
    (levelwiseWeakEquivalences.{u} n).Q (levelwiseWeakEquivalences.{u} n) (toFibrant b)
    (toFibrant_mem b), Iso.hom_inv_id]
  rw [SSet.mapπ₀_mk, coherentNatIso_ofNatTrans, Category.id_comp]
  rfl

/-- The action of a morphism becomes composition with it. -/
theorem ofCoherent_act {a a' b : InftyNCat.{u} n}
    (m : (levelwiseWeakEquivalences.{u} n).Q.obj a ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj a')
    (x : SSet.π₀ (coherentNat a'.obj b.obj)) : ofCoherent (hoAct b m x) = m ≫ ofCoherent x := by
  have key : ∀ g : StructuredArrow ((levelwiseWeakEquivalences.{u} n).Q.obj a)
      (levelwiseWeakEquivalences.{u} n).Q, ∀ y : SSet.π₀ (coherentNat g.right.obj b.obj),
      ofCoherent (hoAct b g.hom y) = g.hom ≫ ofCoherent y := by
    intro g
    induction g using Localization.induction_structuredArrow
      (levelwiseWeakEquivalences.{u} n).Q (levelwiseWeakEquivalences.{u} n) with
    | hP₀ =>
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right]
      intro y
      rw [hoAct_id, Category.id_comp]
    | hP₁ f φ hφ =>
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right] at hφ ⊢
      intro y
      rw [hoAct_comp, hφ, hoAct_map, ofCoherent_precomp, Category.assoc]
    | hP₂ w hw φ hφ =>
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right] at hφ ⊢
      intro y
      obtain ⟨z, hz⟩ := (Bridge.isWeakEquivalence_precomp (fun K => hw K.unop)
        (kanComplex_space_obj b)).bijective_mapπ₀.2 y
      rw [hoAct_comp, hoAct_inv_eq b w hw hz, hφ, Category.assoc]
      refine congrArg (φ ≫ ·) ?_
      rw [Iso.eq_inv_comp, Localization.isoOfHom_hom, ← ofCoherent_precomp, hz]
  exact key (StructuredArrow.mk m) x

/-- The component of the morphism of a component is that component. -/
theorem toCoherent_ofCoherent {a b : InftyNCat.{u} n}
    (x : SSet.π₀ (coherentNat a.obj b.obj)) : toCoherent (ofCoherent x) = x := by
  obtain ⟨f, hf⟩ := exists_map_fibrantObj x
  -- the identity of the cobar construction, as a transformation back to `b`
  obtain ⟨z, hz⟩ := (isWeakEquivalence_of_isIso
    (Bridge.coherentNatIso (fibrantObj b).obj b.obj).hom).bijective_mapπ₀.2
      (SSet.π₀.mk (Canon.mapSpace.ofHom (𝟙 (fibrantObj b).obj)))
  rw [toCoherent, ofCoherent_eq f hf, hoAct_comp, hoAct_inv_eq b (toFibrant b) (toFibrant_mem b)
    (y := z) ?_, hoAct_map]
  · apply (isWeakEquivalence_of_isIso (Bridge.coherentNatIso a.obj b.obj).hom).bijective_mapπ₀.1
    rw [hf, ← SSet.mapπ₀_comp_apply, Bridge.precomp_coherentNatIso, SSet.mapπ₀_comp_apply, hz,
      SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom]
    exact congrArg (fun t => SSet.π₀.mk (Canon.mapSpace.ofHom t)) (Category.comp_id _)
  · apply (isWeakEquivalence_of_isIso (Bridge.coherentNatIso b.obj b.obj).hom).bijective_mapπ₀.1
    rw [← SSet.mapπ₀_comp_apply, Bridge.precomp_coherentNatIso, SSet.mapπ₀_comp_apply, hz,
      SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom, SSet.mapπ₀_mk, coherentNatIso_ofNatTrans,
      Category.id_comp]
    exact congrArg (fun t => SSet.π₀.mk (Canon.mapSpace.ofHom t)) (Category.comp_id _)

/-- **Functors up to equivalence are the components of the coherent transformations.** -/
noncomputable def hoHomEquiv (a b : InftyNCat.{u} n) :
    ((levelwiseWeakEquivalences.{u} n).Q.obj a ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj b) ≃
      SSet.π₀ (coherentNat a.obj b.obj) where
  toFun := toCoherent
  invFun := ofCoherent
  left_inv m := by rw [toCoherent, ofCoherent_act, ofCoherent_id, Category.comp_id]
  right_inv := toCoherent_ofCoherent

/-- The class of a strict map is the component of that map. -/
theorem hoHomEquiv_map {a b : InftyNCat.{u} n} (f : a ⟶ b) :
    hoHomEquiv a b ((levelwiseWeakEquivalences.{u} n).Q.map f) =
      SSet.π₀.mk (coherentNat.ofNatTrans f.hom) := by
  change toCoherent ((levelwiseWeakEquivalences.{u} n).Q.map f) = _
  rw [toCoherent, hoAct_map, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans, Category.comp_id]

/-- A map in front acts by precomposition. -/
theorem hoHomEquiv_map_comp {a a' b : InftyNCat.{u} n} (f : a ⟶ a')
    (m : (levelwiseWeakEquivalences.{u} n).Q.obj a' ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj b) :
    hoHomEquiv a b ((levelwiseWeakEquivalences.{u} n).Q.map f ≫ m) =
      SSet.mapπ₀ (coherentNat.precomp f.hom b.obj) (hoHomEquiv a' b m) :=
  (hoAct_comp b _ m _).trans (hoAct_map b f _)

/-- A map behind acts by postcomposition. -/
theorem hoHomEquiv_comp_map {a b b' : InftyNCat.{u} n}
    (m : (levelwiseWeakEquivalences.{u} n).Q.obj a ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj b)
    (g : b ⟶ b') :
    hoHomEquiv a b' (m ≫ (levelwiseWeakEquivalences.{u} n).Q.map g) =
      SSet.mapπ₀ (coherentNat.postcomp a.obj g.hom) (hoHomEquiv a b m) := by
  obtain ⟨x, rfl⟩ := (hoHomEquiv a b).symm.surjective m
  rw [Equiv.apply_symm_apply]
  obtain ⟨f, hf⟩ := exists_map_fibrantObj x
  change hoAct b' (ofCoherent x ≫ _) _ = _
  conv_rhs => rw [← toCoherent_ofCoherent x]
  rw [toCoherent, ofCoherent_eq f hf]
  obtain ⟨z, hz⟩ := (Bridge.isWeakEquivalence_precomp
    (fun K => toFibrant_mem b K.unop) (kanComplex_space_obj b)).bijective_mapπ₀.2
      (SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 b.obj)))
  rw [hoAct_comp, hoAct_comp, hoAct_comp, hoAct_inv_eq b (toFibrant b) (toFibrant_mem b) hz,
    hoAct_inv_eq b' (toFibrant b) (toFibrant_mem b)
      (y := SSet.mapπ₀ (coherentNat.postcomp _ g.hom) z) ?_, hoAct_map, hoAct_map,
    ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, coherentNat.precomp_postcomp]
  rw [← SSet.mapπ₀_comp_apply, coherentNat.precomp_postcomp, SSet.mapπ₀_comp_apply, hz,
    hoAct_map, SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans,
    coherentNat.precomp_ofNatTrans, Category.id_comp, Category.comp_id]

/-- Composition with a strict map is bijective exactly when precomposition with it is bijective
on components. -/
theorem bijective_Q_map_comp_iff {a a' : InftyNCat.{u} n} (f : a ⟶ a') (b : InftyNCat.{u} n) :
    (Function.Bijective fun m : (levelwiseWeakEquivalences.{u} n).Q.obj a' ⟶
        (levelwiseWeakEquivalences.{u} n).Q.obj b =>
      (levelwiseWeakEquivalences.{u} n).Q.map f ≫ m) ↔
      Function.Bijective (SSet.mapπ₀ (coherentNat.precomp f.hom b.obj)) := by
  rw [← Function.Bijective.of_comp_iff _ (hoHomEquiv a' b).bijective]
  exact (Function.Bijective.of_comp_iff' (hoHomEquiv a b).bijective _).symm.trans
    (iff_of_eq (congrArg Function.Bijective (funext (hoHomEquiv_map_comp f))))

end HigherFusion.Condensation
