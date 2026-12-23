import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor.StableLift
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Cocomplete
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ConstantDiagram
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.DerivedCategory.DerivedEquivalence
import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.ArrowFillersLift
import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation
import Canon.Lemmas.InfinityCat.TerminalColimit
import Canon.Lemmas.FurtherNotions.FilteredAlgebras.SiftedNerve
import Canon.Lemmas.SatakeTheory.Existence.Pairs.MemberSums
import Canon.Lemmas.SatakeTheory.IndCompletion.FilteredColimitsNerve
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Tests for colimits of functors between derived categories

The colimit has maps from the functors of the diagram, and to every functor of the family under it.
It is the last functor of a diagram that has one, and a map from a compact object to a filtered
colimit comes from one of the functors. Example: the derived category of a ring.
-/

namespace ComplementaryLemmas.StableLift

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  FurtherTheory.DerivedInfinityCategory

universe w u v u₁ v₁ u₂ v₂

variable {I : Type u} [Category.{v} I] {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
  [Category.{v₂} B] {G : I ⥤ A ⥤ B} (L : StableLift.{w} G) {J : Type} [SmallCategory J] (H : J ⥤ I)

/-- Functors joined by an invertible edge are isomorphic on homotopy categories. -/
theorem nonempty_functor_iso {F F' : ((ihom L.source).obj L.target) _⦋0⦌} (e : Edge F F')
    (he : InfinityCat.IsInvertibleEdge e) : Nonempty (L.functor F ≅ L.functor F') := by
  have := L.isStable_source.quasicategory
  have := L.isStable_target.quasicategory
  obtain ⟨i⟩ := he.nonempty_invStruct
  have key (k : ((ihom L.source).obj L.target) _⦋0⦌) : lift (SSet.const k) (𝟙 L.source) ≫
      (lift (snd ((ihom L.source).obj L.target) L.source) (fst _ _) ≫
        (ihom.ev L.source).app L.target) = homOfVertex k := by
    rw [comp_lift_assoc, lift_snd, lift_fst]
    ext m x
    rfl
  obtain ⟨φ⟩ := Export.nonempty_iso_hoFunctor_of_edge (E := L.target) _ (key F) (key F') e i
  exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight φ _)⟩

/-- An edge between functors gives a map of the functors of homotopy categories. At `X` it is the
value of the edge at `X`. -/
theorem exists_functor_hom {F F' : ((ihom L.source).obj L.target) _⦋0⦌} (e : Edge F F') :
    ∃ t : L.functor F ⟶ L.functor F', ∀ X : A,
      ∃ a : Edge ((homOfVertex F).app _ (L.sourceEquiv.inverse.obj X).as.as)
        ((homOfVertex F').app _ (L.sourceEquiv.inverse.obj X).as.as),
        a.edge = (evalAt L.target (L.sourceEquiv.inverse.obj X).as.as).app _ e.edge ∧
          t.app X = L.targetEquiv.functor.map (Truncated.HomotopyCategory.homMk a.toTruncated) := by
  have := L.isStable_target.quasicategory
  have key (k : ((ihom L.source).obj L.target) _⦋0⦌) (i : Fin 2)
      (h : (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm i) = k) :
      lift (𝟙 L.source) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        MonoidalClosed.uncurry (yonedaEquiv.symm e.edge) = homOfVertex k := by
    subst h
    rw [homOfVertex, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
      lift_whiskerLeft_assoc, const_comp, SSet.yonedaEquiv_symm_zero, comp_const]
  have h₀ : ι₀ ≫ MonoidalClosed.uncurry (yonedaEquiv.symm e.edge) = homOfVertex F :=
    key F 0 (InfinityCat.yonedaEquiv_symm_edge_app e).1
  have h₁ : ι₁ ≫ MonoidalClosed.uncurry (yonedaEquiv.symm e.edge) = homOfVertex F' :=
    key F' 1 (InfinityCat.yonedaEquiv_symm_edge_app e).2
  refine ⟨Functor.whiskerLeft _ (Functor.whiskerRight (InfinityCat.hoNatTrans _ h₀ h₁) _), fun X =>
    ⟨InfinityCat.MapEdge.component _ h₀ h₁ _, ?_, rfl⟩⟩
  refine (congrArg SSet.yonedaEquiv (InfinityCat.comp_evalAt (SSet.yonedaEquiv.symm e.edge)
    (L.sourceEquiv.inverse.obj X).as.as).symm).trans ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The colimit does not depend on the choice of a colimit of the lifted diagram. -/
theorem nonempty_colimit_iso
    {h : nerve (AsSmall.{max w u v} J) ⊗ Δ[1] ⟶ (ihom L.source).obj L.target}
    {F : ((ihom L.source).obj L.target) _⦋0⦌} (h₀ : ι₀ ≫ h = L.diagram H)
    (hF : InfinityCat.IsColimitCocone h F) : Nonempty (L.colimit H ≅ L.functor F) := by
  obtain ⟨h₀', hF'⟩ := (L.exists_isColimitCocone H).choose_spec.choose_spec
  obtain ⟨e, he⟩ := hF'.exists_isInvertibleEdge hF (h₀'.trans h₀.symm)
  exact L.nonempty_functor_iso e he

/-- A family of functors, restricted to one index. -/
theorem nonempty_uncurry_iso {X : Type*} [Category* X] {P : X ⥤ I} {Q Q' : X ⥤ A} {i : I}
    (p : P ≅ (Functor.const X).obj i) (q : Q ≅ Q') :
    Nonempty (Functor.prod' P Q ⋙ Functor.uncurry.obj G ≅ Q' ⋙ G.obj i) := by
  refine ⟨NatIso.ofComponents
    (fun x => (G.mapIso (p.app x)).app (Q.obj x) ≪≫ (G.obj i).mapIso (q.app x)) fun {x y} f => ?_⟩
  have h : (G.map (P.map f)).app (Q.obj x) ≫ (G.map (p.hom.app y)).app (Q.obj x) =
      (G.map (p.hom.app x)).app (Q.obj x) := by
    rw [← NatTrans.comp_app, ← G.map_comp, p.hom.naturality f]
    simp
  simp [← Functor.map_comp, reassoc_of% h]

/-- The homotopy category of the nerve of a category is the category. -/
theorem counit_hoObj {C : Type u} [SmallCategory C] (c : C) :
    (nerveAdjunction.counit.app (Cat.of C)).toFunctor.obj (hoObj (nerveEquiv.symm c)) = c :=
  CategoryTheory.Functor.congr_obj (congrArg Cat.Hom.toFunctor
    (nerveAdjunction.counit.naturality (Functor.fromPUnit.{u} c).toCatHom))
    (hoObj (nerveEquiv.symm ⟨PUnit.unit⟩))

/-- The `i`-th functor of the lift gives `G i`. -/
theorem nonempty_functor_family_iso (i : I) :
    Nonempty (L.functor ((MonoidalClosed.curry L.family).app _
      (nerveEquiv.symm (AsSmall.up.obj i))) ≅ G.obj i) := by
  let v : (nerve (AsSmall.{max w u v} I)) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj i)
  have key (w : nerve (AsSmall.{max w u v} I) ⟶ (ihom L.source).obj L.target) :
      homOfVertex (w.app _ v) = lift (𝟙 L.source) (SSet.const v) ≫ MonoidalClosed.uncurry w := by
    rw [homOfVertex, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
      lift_whiskerLeft_assoc, const_comp, SSet.yonedaEquiv_symm_zero, comp_const]
  have h := key (MonoidalClosed.curry L.family)
  rw [MonoidalClosed.uncurry_curry] at h
  let l := (hoFunctor.map (lift (𝟙 L.source) (SSet.const v))).toFunctor
  have e : (hoFunctor.map (homOfVertex ((MonoidalClosed.curry L.family).app _ v))).toFunctor =
      l ⋙ (hoFunctor.map L.family).toFunctor := by
    rw [h, hoFunctor.map_comp]
    rfl
  have e₁ : l ⋙ (hoFunctor.map (fst L.source _)).toFunctor = 𝟭 _ := by
    have := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (lift (𝟙 L.source) (SSet.const v))
      (fst L.source (nerve (AsSmall.{max w u v} I))))
    rw [lift_fst, hoFunctor.map_id] at this
    exact this.symm
  have e₂ : l ⋙ (hoFunctor.map (snd L.source _)).toFunctor =
      (Functor.const _).obj (hoObj v) := by
    have := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (lift (𝟙 L.source) (SSet.const v))
      (snd L.source (nerve (AsSmall.{max w u v} I))))
    rw [lift_snd] at this
    exact this.symm.trans (SatakeTheory.mapHomotopyCategory_const v)
  let c := (nerveAdjunction.counit.app (Cat.of (AsSmall.{max w u v} I))).toFunctor ⋙ AsSmall.down
  have hc : c.obj (hoObj v) = i :=
    congrArg (fun z : AsSmall.{max w u v} I => AsSmall.down.obj z) 
      (counit_hoObj (C := AsSmall.{max w u v} I) (AsSmall.up.obj i))
  obtain ⟨φ⟩ := nonempty_uncurry_iso (G := G) (i := i)
    (P := L.sourceEquiv.inverse ⋙ l ⋙ (hoFunctor.map (snd L.source _)).toFunctor ⋙ c)
    (Q := L.sourceEquiv.inverse ⋙ l ⋙ (hoFunctor.map (fst L.source _)).toFunctor ⋙
      L.sourceEquiv.functor) (Q' := 𝟭 A)
    (Functor.isoWhiskerLeft L.sourceEquiv.inverse (Functor.isoWhiskerRight (eqToIso e₂) c) ≪≫
      Functor.isoWhiskerLeft L.sourceEquiv.inverse (Functor.constComp _ _ c ≪≫
        (Functor.const _).mapIso (eqToIso hc)))
    (Functor.isoWhiskerLeft L.sourceEquiv.inverse
      (Functor.isoWhiskerRight (eqToIso e₁) L.sourceEquiv.functor) ≪≫ L.sourceEquiv.counitIso)
  exact ⟨Functor.isoWhiskerLeft L.sourceEquiv.inverse
    (Functor.isoWhiskerRight (eqToIso e) L.targetEquiv.functor ≪≫ Functor.isoWhiskerLeft l L.iso) ≪≫
      φ ≪≫ (G.obj i).leftUnitor⟩

/-- The lifted diagram at `j` is the lift at `H j`. -/
theorem diagram_app (j : J) :
    (L.diagram H).app (Opposite.op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj j)) =
      (MonoidalClosed.curry L.family).app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (AsSmall.up.obj (H.obj j))) :=
  congrArg ((MonoidalClosed.curry L.family).app (Opposite.op ⦋0⦌)) (nerveEquiv.injective rfl)

/-- The colimit has a map from every `G (H j)`. -/
theorem nonempty_hom_colimit (j : J) : Nonempty (G.obj (H.obj j) ⟶ L.colimit H) := by
  obtain ⟨h₀, h₁, -⟩ := (L.exists_isColimitCocone H).choose_spec.choose_spec
  obtain ⟨a⟩ := L.nonempty_functor_family_iso (H.obj j)
  obtain ⟨b, -⟩ := L.exists_functor_hom ((InfinityCat.MapEdge.component _ h₀ h₁
    (nerveEquiv.symm (AsSmall.up.obj j))).ofEq (L.diagram_app H j) (SSet.const_app_vertex _ _))
  exact ⟨a.inv ≫ b⟩

/-- The colimit has a map to `G i` for every `i` under the diagram. -/
theorem nonempty_colimit_hom (c : Cocone H) : Nonempty (L.colimit H ⟶ G.obj c.pt) := by
  obtain ⟨h₀, hF⟩ := (L.exists_isColimitCocone H).choose_spec.choose_spec
  obtain ⟨a⟩ := L.nonempty_functor_family_iso c.pt
  let α : AsSmall.down ⋙ H ⋙ AsSmall.up ⟶
      (Functor.const (AsSmall.{max w u v} J)).obj (AsSmall.up.obj c.pt : AsSmall.{max w u v} I) :=
    Functor.whiskerRight (Functor.whiskerLeft AsSmall.down c.ι) AsSmall.up
  have hα : ι₁ ≫ InfinityCat.nerveHomotopy α ≫ MonoidalClosed.curry L.family =
      SSet.const ((MonoidalClosed.curry L.family).app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (AsSmall.up.obj c.pt))) := by
    rw [← Category.assoc, InfinityCat.ι₁_nerveHomotopy, InfinityCat.nerveMap_const]
    exact SSet.const_comp _ _
  obtain ⟨_, ⟨e⟩⟩ := hF.exists_edge_coconeVertexOf (c := InfinityCat.nerveHomotopy α ≫ _)
    ((InfinityCat.ι₀_nerveHomotopy_assoc α _).trans h₀.symm) hα
  obtain ⟨b, -⟩ := L.exists_functor_hom ((e.map (InfinityCat.altSlice.forget _)).ofEq
    (yonedaEquiv_const _) (yonedaEquiv_const _))
  exact ⟨b ≫ a.hom⟩

/-- Over a category with a terminal object `t`, the colimit is `G (H t)`. -/
theorem nonempty_colimit_iso_of_isTerminal {t : J} (ht : IsTerminal t) :
    Nonempty (L.colimit H ≅ G.obj (H.obj t)) := by
  have := L.isStable_target.quasicategory
  have hu : IsTerminal (AsSmall.up.obj t : AsSmall.{max w u v} J) :=
    IsTerminal.ofUniqueHom (fun j => ⟨ht.from (AsSmall.down.obj j)⟩) fun _ _ =>
      ULift.down_injective (ht.hom_ext _ _)
  let α : 𝟭 (AsSmall.{max w u v} J) ⟶ (Functor.const _).obj (AsSmall.up.obj t) :=
    { app := fun j => hu.from j }
  obtain ⟨a⟩ := L.nonempty_colimit_iso H
    ((InfinityCat.ι₀_nerveHomotopy_assoc α (L.diagram H)).trans (Category.id_comp _))
    (InfinityCat.isColimitCocone_nerveHomotopy_of_isTerminal hu α (L.diagram H))
  obtain ⟨b⟩ := L.nonempty_functor_family_iso (H.obj t)
  rw [← L.diagram_app] at b
  exact ⟨a ≪≫ b⟩

/-- `B` has a zero object: a lift to the nerve of an ordered set, in which the colimit is the
supremum, is excluded. -/
theorem hasZeroObject (L : StableLift.{w} G) : HasZeroObject B := by
  have := L.isStable_target.quasicategory
  obtain ⟨z, hz⟩ := InfinityCat.hasZeroObject_hoFunctor L.isStable_target.exists_zero
  exact ⟨⟨L.targetEquiv.functor.obj z,
    fun y => (hz.1 _).map fun h => @Equiv.unique _ _ h (L.targetEquiv.toAdjunction.homEquiv z y),
    fun y => (hz.2 _).map fun h =>
      @Equiv.unique _ _ h (L.targetEquiv.symm.toAdjunction.homEquiv y z).symm⟩⟩

/-- Edges with the same simplices have the same composites. -/
theorem homMk_comp_of_edge_eq {X : SSet.{u}} {a b c a' b' c' : X _⦋0⦌} {p : Edge a b}
    {q : Edge b c} {r : Edge a c} {p' : Edge a' b'} {q' : Edge b' c'} {r' : Edge a' c'}
    (hp : p.edge = p'.edge) (hq : q.edge = q'.edge) (hr : r.edge = r'.edge)
    (h : Truncated.HomotopyCategory.homMk p'.toTruncated ≫
      Truncated.HomotopyCategory.homMk q'.toTruncated =
        Truncated.HomotopyCategory.homMk r'.toTruncated) :
    Truncated.HomotopyCategory.homMk p.toTruncated ≫
      Truncated.HomotopyCategory.homMk q.toTruncated =
        Truncated.HomotopyCategory.homMk r.toTruncated := by
  obtain rfl : a = a' := p.src_eq.symm.trans ((congrArg _ hp).trans p'.src_eq)
  obtain rfl : b = b' := p.tgt_eq.symm.trans ((congrArg _ hp).trans p'.tgt_eq)
  obtain rfl : c = c' := q.tgt_eq.symm.trans ((congrArg _ hq).trans q'.tgt_eq)
  obtain rfl := Edge.ext hp
  obtain rfl := Edge.ext hq
  obtain rfl := Edge.ext hr
  exact h

/-- A map from a compact object to the value of a filtered colimit factors through a value of one
of the functors `G (H j)`. -/
theorem exists_factor [IsFiltered J] {k : L.target _⦋0⦌}
    (hk : SSet.IsCardinalCompact.{0} Cardinal.aleph0 k) (X : A)
    (f : L.targetEquiv.functor.obj (hoObj k) ⟶ (L.colimit H).obj X) :
    ∃ (j : J) (g : L.targetEquiv.functor.obj (hoObj k) ⟶ (G.obj (H.obj j)).obj X)
      (t : G.obj (H.obj j) ⟶ L.colimit H), g ≫ t.app X = f := by
  have := L.isStable_target.quasicategory
  obtain ⟨h₀, hF⟩ := (L.exists_isColimitCocone H).choose_spec.choose_spec
  let x : L.source _⦋0⦌ := (L.sourceEquiv.inverse.obj X).as.as
  have hx := hF.evalAt (fun y => by
    rw [← Category.assoc, h₀]
    exact InfinityCat.hasColimitsOfShape_of_isCocomplete.{0} L.hasSmallColimits
      (small_nerve_asSmall J) _) x
  have hv (F : ((ihom L.source).obj L.target) _⦋0⦌) :
      (evalAt L.target x).app _ F = (homOfVertex F).app _ x := by
    have h : homOfVertex F = lift (𝟙 _) (SSet.const F) ≫ (ihom.ev L.source).app L.target := by
      rw [homOfVertex, SSet.yonedaEquiv_symm_zero, MonoidalClosed.uncurry_eq,
        lift_whiskerLeft_assoc, comp_const]
    rw [h]
    change ((ihom.ev L.source).app L.target).app (Opposite.op ⦋0⦌) ((SSet.const x).app _ F, F) =
      ((ihom.ev L.source).app L.target).app (Opposite.op ⦋0⦌) (x, (SSet.const F).app _ x)
    rw [SSet.const_app_vertex, SSet.const_app_vertex]
  obtain ⟨f', rfl⟩ := L.targetEquiv.functor.map_surjective f
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq f'
  have : IsFiltered (AsSmall.{max w u v} J) := IsFiltered.of_equivalence AsSmall.equiv
  have ⟨j₀⟩ := IsFiltered.nonempty (C := AsSmall.{max w u v} J)
  obtain ⟨j', g, l, hl, hg⟩ := hx.exists_factor_of_isCardinalCompact (κ := Cardinal.aleph0) hk
    (small_nerve_asSmall J) SatakeTheory.IndCompletion.isCardinalFiltered_nerve
    ⟨nerveEquiv.symm j₀⟩ (e.ofEq rfl (hv _).symm)
  obtain ⟨j, rfl⟩ : ∃ j : J, j' = nerveEquiv.symm (AsSmall.up.obj j) :=
    ⟨AsSmall.down.obj (nerveEquiv j'), (nerveEquiv.symm_apply_apply j').symm⟩
  obtain ⟨a⟩ := L.nonempty_functor_family_iso (H.obj j)
  rw [← L.diagram_app] at a
  obtain ⟨t, ht⟩ := L.exists_functor_hom ((InfinityCat.MapEdge.component _ h₀ hF.choose
    (nerveEquiv.symm (AsSmall.up.obj j))).ofEq rfl (SSet.const_app_vertex _ _))
  obtain ⟨b, hb, hbt⟩ := ht X
  let g' : Edge k ((homOfVertex ((L.diagram H).app _
      (nerveEquiv.symm (AsSmall.up.obj j)))).app _ x) :=
    g.ofEq rfl (by rw [← Category.assoc, h₀, ← hv]; rfl)
  refine ⟨j, L.targetEquiv.functor.map (Truncated.HomotopyCategory.homMk g'.toTruncated) ≫
    a.hom.app X, a.inv ≫ t, ?_⟩
  have hlb : b.edge = l.edge := by
    rw [hb, hl]
    exact (SSet.yonedaEquiv_comp _ _).symm
  have key := homMk_comp_of_edge_eq (p := g') (q := b) (r := e) (p' := g) (q' := l)
    (r' := e.ofEq rfl (hv _).symm) rfl hlb rfl hg
  have ha : a.hom.app X ≫ (a.inv ≫ t).app X = t.app X :=
    congrArg (fun z : _ ⟶ L.functor _ => z.app X) (a.hom_inv_id_assoc t)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ha.trans hbt)).trans
    ((L.targetEquiv.functor.map_comp _ _).symm.trans (congrArg L.targetEquiv.functor.map key)))

/-- A filtered colimit of a constant diagram is its value. -/
theorem nonempty_colimit_iso_of_eq_const [IsFiltered J] {F : ((ihom L.source).obj L.target) _⦋0⦌}
    (h : L.diagram H = SSet.const F) (j : J) : Nonempty (L.colimit H ≅ G.obj (H.obj j)) := by
  have := L.isStable_target.quasicategory
  have : IsFiltered (AsSmall.{max w u v} J) := IsFiltered.of_equivalence AsSmall.equiv
  have hj := L.diagram_app H j
  rw [h] at hj
  obtain ⟨a⟩ := L.nonempty_colimit_iso H ((comp_const _ _).trans h.symm)
    (FoundationalLemmas.isColimitCocone_const_of_isSifted
      (FurtherNotions.isSifted_nerve_of_isFiltered _) _)
  obtain ⟨b⟩ := L.nonempty_functor_family_iso (H.obj j)
  rw [← (const_app_vertex _ _).symm.trans hj] at b
  exact ⟨a ≪≫ b⟩

/-- The colimit of the constant diagram at `i` over a filtered category is `G i`. -/
theorem nonempty_colimit_const_iso [IsFiltered J] (i : I) :
    Nonempty (L.colimit ((Functor.const J).obj i) ≅ G.obj i) :=
  have ⟨j⟩ := IsFiltered.nonempty (C := J)
  L.nonempty_colimit_iso_of_eq_const ((Functor.const J).obj i)
    ((congrArg (· ≫ MonoidalClosed.curry L.family) (InfinityCat.nerveMap_const
      (AsSmall.up.obj i : AsSmall.{max w u v} I))).trans (const_comp _ _)) j

attribute [local instance] HasDerivedCategory.standard

/-- Example: the derived category of a ring, with the identity for every `i`. -/
noncomputable def derivedIdentity (R : Type) [Ring R] (I : Type) [SmallCategory I] :
    StableLift.{1} ((Functor.const I).obj (𝟭 (DerivedCategory (ModuleCat.{0} R)))) :=
  have : (InfinityCat.DerivedHo.toDerived (ModuleCat.{0} R)).IsEquivalence :=
    InfinityCat.DerivedHo.isEquivalence_toDerived.{_, 0}
  { source := InfinityCat.derivedInfinityCategory (ModuleCat.{0} R)
    target := InfinityCat.derivedInfinityCategory (ModuleCat.{0} R)
    isStable_source := isStableCategory_derivedInfinityCategory _
    isStable_target := isStableCategory_derivedInfinityCategory _
    hasSmallColimits := isCocomplete_derivedInfinityCategory.{0} _
    sourceEquiv := (InfinityCat.DerivedHo.toDerived (ModuleCat.{0} R)).asEquivalence
    targetEquiv := (InfinityCat.DerivedHo.toDerived (ModuleCat.{0} R)).asEquivalence
    family := fst _ _
    iso := NatIso.ofComponents fun _ => Iso.refl _ }

/-- Its colimit over a filtered category is the identity. Ordinary colimits of this kind need not
exist: for `R = k[X]` the derived category has no colimits of sequences. -/
theorem nonempty_derivedIdentity_colimit_iso (R : Type) [Ring R] {I J : Type} [SmallCategory I]
    [SmallCategory J] [IsFiltered J] (H : J ⥤ I) :
    Nonempty ((derivedIdentity R I).colimit H ≅ 𝟭 _) := by
  let L := derivedIdentity R I
  have ⟨j⟩ := IsFiltered.nonempty (C := J)
  refine L.nonempty_colimit_iso_of_eq_const H (F := (MonoidalClosed.curry (fst L.source Δ[0])).app _
    (stdSimplex.obj₀Equiv.symm 0)) ?_ j
  have e : fst L.source (nerve (AsSmall.{1} I)) =
      L.source ◁ SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ fst L.source Δ[0] :=
    (whiskerLeft_fst _ _).symm
  change nerveMap _ ≫ MonoidalClosed.curry (fst L.source _) = _
  rw [e, MonoidalClosed.curry_natural_left, const_comp, comp_const]
  rfl

end ComplementaryLemmas.StableLift
