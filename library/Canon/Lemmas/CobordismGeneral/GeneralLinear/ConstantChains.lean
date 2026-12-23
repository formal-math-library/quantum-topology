import Canon.Lemmas.CobordismGeneral.GeneralLinear.Basic
import Canon.Lemmas.HigherCat.HomotopyColimitInvariance
import Canon.Lemmas.HigherCat.ToComponents

/-!
# Constant chains in a homotopy colimit, and orbits of a homotopy colimit

When the index category has an initial object `j₀`, the homotopy colimit of a constant diagram is
the product of its value with a weakly contractible nerve.  Hence a map into the value at `j₀`
whose composites to all values are monomorphisms and weak homotopy equivalences gives one, by
the constant chains, into the homotopy colimit.  For a diagram of simplicial sets with an action
of a simplicial group, the orbits of the homotopy colimit are the homotopy colimit of the orbits,
and the action on the homotopy colimit is free when it is free on the values.

## Main results

* `CobordismGeneral.cell_mk₀`: the constant chains are the cells of the chains of length zero.
* `CobordismGeneral.isWeakEquivalence_comp_ofObj`, `CobordismGeneral.mono_comp_ofObj`.
* `CobordismGeneral.isIso_orbitHocolim`, `CobordismGeneral.orbitHocolim_ofObj`.
* `CobordismGeneral.smulSimplex_injective`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HigherCat

namespace CobordismGeneral

variable {J : Type u} [SmallCategory J]

section Const

variable (J) in
/-- The projection of the homotopy colimit of a constant diagram to its value. -/
def constHocolimFst (K : SSet.{u}) :
    (homotopyColimit J).obj ((Functor.const J).obj K) ⟶ K where
  app k := ↾fun c => ((c : ComposableArrows _ _).obj 0).2
  naturality k k' θ := by
    ext c
    have h := ((c : ComposableArrows _ _).map
      (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).2
    exact congrArg (fun x => K.map θ x) h.symm

variable (J) in
/-- The map from the homotopy colimit of a constant diagram to the product of its value with
the nerve of the index category. -/
def constHocolimProd (K : SSet.{u}) :
    (homotopyColimit J).obj ((Functor.const J).obj K) ⟶ K ⊗ nerve J :=
  lift (constHocolimFst J K) (homotopyColimit.toNerve _)

/-- The homotopy colimit of a constant diagram is the product of its value with the nerve of the
index category. -/
theorem isIso_constHocolimProd (K : SSet.{u}) : IsIso (constHocolimProd J K) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun k => (isIso_iff_bijective _).2 ⟨fun c c' h => ?_, fun z => ?_⟩
  · obtain ⟨hx, hπ⟩ := Prod.ext_iff.1 h
    let c₁ : Fin (k.unop.len + 1) ⥤ (((Functor.const J).obj K).flip.obj k).Elements := c
    let c₂ : Fin (k.unop.len + 1) ⥤ (((Functor.const J).obj K).flip.obj k).Elements := c'
    exact homotopyColimit.elements_chain_ext c₁ c₂ hπ
      (Sigma.ext (Functor.congr_obj hπ 0) (heq_of_eq hx))
  · obtain ⟨x, σ⟩ := z
    let σ₁ : Fin (k.unop.len + 1) ⥤ J := σ
    exact ⟨({ obj := fun i => ⟨σ₁.obj i, x⟩
              map := fun f => ⟨σ₁.map f, rfl⟩
              map_id := fun i => Subtype.ext (σ₁.map_id i)
              map_comp := fun f g => Subtype.ext (σ₁.map_comp f g) } :
        Fin (k.unop.len + 1) ⥤ (((Functor.const J).obj K).flip.obj k).Elements), rfl⟩

/-- The nerve of a category with an initial object is weakly contractible. -/
theorem isWeakEquivalence_toUnit_nerve_of_isInitial {j₀ : J} (hj₀ : IsInitial j₀) :
    IsWeakEquivalence (toUnit (nerve J)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (nerveConstPoint j₀) ?_
    (congrArg HomotopyClass.mk (toUnit_unique _ _))
  have e : toUnit (nerve J) ≫ nerveConstPoint j₀ = nerveMap ((Functor.const J).obj j₀) := by
    ext k c
    rfl
  rw [e, ← nerveMap_id]
  exact homotopyClass_nerveMap_eq
    ({ app := fun c => hj₀.to c, naturality := fun _ _ _ => hj₀.hom_ext _ _ } :
      (Functor.const J).obj j₀ ⟶ 𝟭 J)

/-- The constant chains at an initial object give a weak homotopy equivalence from a simplicial
set to the homotopy colimit of its constant diagram. -/
theorem isWeakEquivalence_ofObj_const {j₀ : J} (hj₀ : IsInitial j₀) (K : SSet.{u}) :
    IsWeakEquivalence (ofObj ((Functor.const J).obj K) j₀) := by
  have := isIso_constHocolimProd (J := J) K
  refine (isWeakEquivalence_of_isIso (constHocolimProd J K)).of_comp_right ?_
  have hfst : IsWeakEquivalence (fst K (nerve J)) := by
    rw [← whiskerLeft_toUnit_comp_rightUnitor_hom]
    exact ((isWeakEquivalence_toUnit_nerve_of_isInitial hj₀).tensor_left K).comp
      (isWeakEquivalence_of_isIso _)
  refine hfst.of_comp_right ?_
  have e : (ofObj ((Functor.const J).obj K) j₀ ≫ constHocolimProd J K) ≫ fst K (nerve J) =
      𝟙 K := by
    ext k x
    rfl
  rw [e]
  exact isWeakEquivalence_of_isIso (Iso.refl K).hom

end Const

section Initial

/-- The cell of a chain of length zero is the projection followed by the constant chains. -/
theorem cell_mk₀ (F : J ⥤ SSet.{u}) (j : J) :
    homotopyColimit.cell F (ComposableArrows.mk₀ j) = fst _ _ ≫ ofObj F j := by
  ext k z
  refine homotopyColimit.elements_chain_ext _ _ rfl ?_
  exact homotopyColimit.pushChain_obj_of_eq_zero F (ComposableArrows.mk₀ j) z.1
    (Fin.fin_one_eq_zero _)

/-- The constant chains at an object form a monomorphism. -/
theorem mono_ofObj (F : J ⥤ SSet.{u}) (j : J) : Mono (ofObj F j) := by
  have : ∀ k, Mono ((ofObj F j).app k) := fun k => by
    rw [mono_iff_injective]
    intro x y h
    exact eq_of_heq (Sigma.mk.inj_iff.1 (Functor.congr_obj h 0)).2
  exact NatTrans.mono_of_mono_app _

/-- A monomorphism into a value, followed by the constant chains, is a monomorphism. -/
theorem mono_comp_ofObj {F : J ⥤ SSet.{u}} {j : J} {A : SSet.{u}} (a : A ⟶ F.obj j) [Mono a] :
    Mono (a ≫ ofObj F j) :=
  have := mono_ofObj F j
  mono_comp a (ofObj F j)

/-- Let `j₀` be initial and `a` a map into the value at `j₀` whose composites to all values are
monomorphisms and weak homotopy equivalences.  Then `a` followed by the constant chains is a weak
homotopy equivalence into the homotopy colimit. -/
theorem isWeakEquivalence_comp_ofObj {F : J ⥤ SSet.{u}} {j₀ : J} (hj₀ : IsInitial j₀)
    {A : SSet.{u}} (a : A ⟶ F.obj j₀) (hmono : ∀ j, Mono (a ≫ F.map (hj₀.to j)))
    (h : ∀ j, IsWeakEquivalence (a ≫ F.map (hj₀.to j))) :
    IsWeakEquivalence (a ≫ ofObj F j₀) := by
  let ψ : (Functor.const J).obj A ⟶ F :=
    { app := fun j => a ≫ F.map (hj₀.to j)
      naturality := fun j j' f => by
        change 𝟙 A ≫ _ = _
        rw [Category.id_comp, Category.assoc, ← Functor.map_comp, hj₀.to_comp] }
  have : ∀ j, Mono (ψ.app j) := hmono
  have hψ := (isWeakEquivalence_ofObj_const hj₀ A).comp
    (isWeakEquivalence_homotopyColimit_map_of_mono ψ h)
  have e : ψ.app j₀ = a := by
    change a ≫ F.map (hj₀.to j₀) = a
    rw [hj₀.hom_ext (hj₀.to j₀) (𝟙 j₀), CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← ofObj_naturality, e] at hψ
  exact hψ

end Initial

section Orbit

variable (G : SSet.{u}) [GrpObj G] (F : J ⥤ Mod SSet.{u} G)

/-- The orbit map of a map of simplicial sets with an action is well defined. -/
theorem orbitRel_hom_app {P Q : Mod SSet.{u} G} (f : P ⟶ Q) {k : SimplexCategoryᵒᵖ}
    {x y : P.X.obj k} (h : orbitRel G P.X k x y) :
    orbitRel G Q.X k (f.hom.app k x) (f.hom.app k y) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, ((isModHom_iff_smulApp G _ _ f.hom).1 inferInstance k g x).symm⟩

/-- The diagram of the orbits of the values of a diagram of simplicial sets with an action. -/
def orbitDiagram : J ⥤ SSet.{u} where
  obj j := orbitSSet G (F.obj j).X
  map {j j'} f :=
    { app := fun k => ↾Quot.map ((F.map f).hom.app k) fun _ _ => orbitRel_hom_app G (F.map f)
      naturality := fun k k' θ => by
        ext x
        induction x using Quot.ind with
        | _ x =>
          exact congrArg (Quot.mk (orbitRel G (F.obj j').X k'))
            (NatTrans.naturality_apply (F.map f).hom θ x) }
  map_id j := by
    ext k x
    induction x using Quot.ind with
    | _ x =>
      exact congrArg (Quot.mk (orbitRel G (F.obj j).X k))
        (congrArg (fun φ : F.obj j ⟶ F.obj j => φ.hom.app k x) (F.map_id j))
  map_comp {j j' j''} f f' := by
    ext k x
    induction x using Quot.ind with
    | _ x =>
      exact congrArg (Quot.mk (orbitRel G (F.obj j'').X k))
        (congrArg (fun φ : F.obj j ⟶ F.obj j'' => φ.hom.app k x) (F.map_comp f f'))

/-- The projection to orbits, natural in the object of the index category. -/
def toOrbits (k : SimplexCategoryᵒᵖ) :
    (F ⋙ Mod.forget G).flip.obj k ⟶ (orbitDiagram G F).flip.obj k where
  app j := ↾Quot.mk (orbitRel G (F.obj j).X k)

/-- Translating does not change orbits. -/
theorem translate_comp_toOrbits {k : SimplexCategoryᵒᵖ} (g : G.obj k) :
    homotopyColimit.translate G F g ≫ toOrbits G F k = toOrbits G F k := by
  ext j x
  exact (Quot.sound ⟨g, rfl⟩).symm

/-- The map from the orbits of the homotopy colimit to the homotopy colimit of the orbits. -/
def orbitHocolim :
    orbitSSet G ((homotopyColimit J).obj (F ⋙ Mod.forget G)) ⟶
      (homotopyColimit J).obj (orbitDiagram G F) where
  app k := ↾Quot.lift
    (fun c : ((homotopyColimit J).obj (F ⋙ Mod.forget G)).obj k =>
      ((c : ComposableArrows _ _) ⋙ NatTrans.mapElements (toOrbits G F k) : ComposableArrows _ _))
    (fun c _ ⟨g, hg⟩ => by
      subst hg
      exact (congrArg (fun a => (c : ComposableArrows _ _) ⋙ NatTrans.mapElements a)
        (translate_comp_toOrbits G F g)).symm)
  naturality k k' θ := by
    ext z
    induction z using Quot.ind with
    | _ z => exact homotopyColimit.elements_chain_ext _ _ rfl rfl

/-- The comparison of orbits sends the orbit of a constant chain to the constant chain of the
orbit. -/
theorem orbitHocolim_ofObj (j : J) {k : SimplexCategoryᵒᵖ} (x : (F.obj j).X.obj k) :
    (orbitHocolim G F).app k
        (Quot.mk _ ((ofObj (F ⋙ Mod.forget G) j).app k x)) =
      (ofObj (orbitDiagram G F) j).app k (Quot.mk _ x) :=
  homotopyColimit.elements_chain_ext _ _ rfl rfl

/-- The orbits of a homotopy colimit are the homotopy colimit of the orbits. -/
theorem isIso_orbitHocolim : IsIso (orbitHocolim G F) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun k => (isIso_iff_bijective _).2 ⟨fun z z' h => ?_, fun d => ?_⟩
  · obtain ⟨c, rfl⟩ := Quot.exists_rep z
    obtain ⟨c', rfl⟩ := Quot.exists_rep z'
    let c₁ : Fin (k.unop.len + 1) ⥤ ((F ⋙ Mod.forget G).flip.obj k).Elements := c
    let c₂ : Fin (k.unop.len + 1) ⥤ ((F ⋙ Mod.forget G).flip.obj k).Elements := c'
    have hπ : c₁ ⋙ CategoryOfElements.π _ = c₂ ⋙ CategoryOfElements.π _ :=
      congrArg (fun d : Fin (k.unop.len + 1) ⥤ ((orbitDiagram G F).flip.obj k).Elements =>
        d ⋙ CategoryOfElements.π _) h
    have key : ∀ a b : ((F ⋙ Mod.forget G).flip.obj k).Elements,
        (⟨a.1, Quot.mk _ a.2⟩ : ((orbitDiagram G F).flip.obj k).Elements) =
          ⟨b.1, Quot.mk _ b.2⟩ →
        ∃ g : G.obj k,
          (⟨a.1, smulApp G (F.obj a.1).X g a.2⟩ : ((F ⋙ Mod.forget G).flip.obj k).Elements) =
            b := by
      rintro ⟨j, x⟩ ⟨j', x'⟩ hab
      obtain ⟨rfl, hab⟩ := Sigma.mk.inj_iff.1 hab
      obtain ⟨g, hg⟩ := orbitRel_of_mk_eq (eq_of_heq hab)
      exact ⟨g, Sigma.ext rfl (heq_of_eq hg)⟩
    obtain ⟨g, hg⟩ := key (c₁.obj 0) (c₂.obj 0) (Functor.congr_obj h 0)
    refine Quot.sound ⟨g, ?_⟩
    exact homotopyColimit.elements_chain_ext (c₁ ⋙ NatTrans.mapElements
      (homotopyColimit.translate G F g)) c₂ hπ hg
  · let d₁ : Fin (k.unop.len + 1) ⥤ ((orbitDiagram G F).flip.obj k).Elements := d
    let σ : ComposableArrows J k.unop.len := d₁ ⋙ CategoryOfElements.π _
    obtain ⟨x, hx⟩ := Quot.exists_rep (d₁.obj 0).2
    refine ⟨Quot.mk _ (homotopyColimit.pushChain (F ⋙ Mod.forget G) σ k x), ?_⟩
    refine homotopyColimit.elements_chain_ext
      (homotopyColimit.pushChain (F ⋙ Mod.forget G) σ k x ⋙
        NatTrans.mapElements (toOrbits G F k)) d₁ rfl ?_
    refine Eq.trans (congrArg (NatTrans.mapElements (toOrbits G F k)).obj
      (homotopyColimit.pushChain_obj_of_eq_zero (F ⋙ Mod.forget G) σ x rfl)) ?_
    exact Sigma.ext rfl (heq_of_eq hx)

variable {G F}

/-- The action on a homotopy colimit of free actions is free. -/
theorem smulSimplex_injective
    (hfree : ∀ (j : J) (k : SimplexCategoryᵒᵖ) (x : (F.obj j).X.obj k),
      Function.Injective fun g : G.obj k => smulApp G (F.obj j).X g x)
    (k : SimplexCategoryᵒᵖ) (c : ((homotopyColimit J).obj (F ⋙ Mod.forget G)).obj k) :
    Function.Injective fun g : G.obj k =>
      smulApp G ((homotopyColimit J).obj (F ⋙ Mod.forget G)) g c := by
  intro g g' h
  let c₁ : Fin (k.unop.len + 1) ⥤ ((F ⋙ Mod.forget G).flip.obj k).Elements := c
  have h0 : (⟨(c₁.obj 0).1, smulApp G (F.obj (c₁.obj 0).1).X g (c₁.obj 0).2⟩ :
      ((F ⋙ Mod.forget G).flip.obj k).Elements) =
      ⟨(c₁.obj 0).1, smulApp G (F.obj (c₁.obj 0).1).X g' (c₁.obj 0).2⟩ :=
    Functor.congr_obj (h : (homotopyColimit.smulSimplex G F g c : Fin (k.unop.len + 1) ⥤ _) = _) 0
  exact hfree _ k (c₁.obj 0).2 (eq_of_heq (Sigma.mk.inj_iff.1 h0).2)

end Orbit

end CobordismGeneral
