import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Fibres
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Predicates
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.ToInvSpace

/-!
# Arrows of homotopy categories have countable support

Let `L` be a construction of simplicial spaces from diagrams of simplicial sets with countable
support at every level.  The arrows of the homotopy category of `L X` are the classes of points
in the homotopy fibres of the end point map of level `1`, two points being identified by a chain
of paths over one pair of end points.  All of this is visible on countable diagrams, so the
arrows, their composition and invertibility, and the space of invertible arrows have countable
support.

## Main definitions

* `CobordismLurie.AnyUniverse.hoArrows L`: the arrows as a construction.
* `CobordismLurie.AnyUniverse.invArrows L`: the invertible arrows as a construction of spaces.

## Main results

* `CobordismLurie.AnyUniverse.isCountablySupported_hoArrows`
* `CobordismLurie.AnyUniverse.isSupportedPred_isComposite`,
  `CobordismLurie.AnyUniverse.isSupportedPred_isIso`,
  `CobordismLurie.AnyUniverse.isSupportedPred_isInvertible`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {D : Type} [SmallCategory D]

section General

variable {F G : (D ⥤ SSet.{u}) ⥤ Type u}

/-- The image of a construction with countable support has countable support when the identified
values are those joined by chains of a supported relation. -/
theorem IsCountablySupported.of_surjective (hF : IsCountablySupported F) (q : F ⟶ G)
    (hq : ∀ X, Function.Surjective (q.app X)) (R : ∀ X, F.obj X → F.obj X → Prop)
    (hR : IsSupportedPred (F := FunctorToTypes.prod F F) fun X p ↦ R X p.1 p.2)
    (hqR : ∀ X a b, R X a b → q.app X a = q.app X b)
    (hRq : ∀ X a b, q.app X a = q.app X b → Relation.EqvGen (R X) a b) :
    IsCountablySupported G where
  exists_preimage X a := by
    obtain ⟨a, rfl⟩ := hq X a
    obtain ⟨W, f, b, hW, rfl⟩ := hF.exists_preimage X a
    exact ⟨W, f, q.app W b, hW, (NatTrans.naturality_apply q f b).symm⟩
  exists_map_eq {W X} f hW a b h := by
    obtain ⟨a, rfl⟩ := hq W a
    obtain ⟨b, rfl⟩ := hq W b
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h
    suffices ∀ x y, Relation.EqvGen (R X) x y →
        ∀ (W : (D ⥤ SSet.{u})) (f : W ⟶ X), IsCountableDiagram W →
        ∀ a b : F.obj W, F.map f a = x → F.map f b = y → ∃ (W' : (D ⥤ SSet.{u}))
          (g : W ⟶ W') (f' : W' ⟶ X), IsCountableDiagram W' ∧ g ≫ f' = f ∧
            q.app W' (F.map g a) = q.app W' (F.map g b) by
      obtain ⟨W', g, f', hW', hg, he⟩ := this _ _ (hRq _ _ _ h) W f hW a b rfl rfl
      exact ⟨W', g, f', hW', hg, by
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, he]⟩
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      intro W f hW a b ha hb
      obtain ⟨W', g, f', hW', hg, h'⟩ := hR.exists_stage f hW (a, b) (by
        show R X (F.map f a) (F.map f b)
        rw [ha, hb]
        exact hxy)
      exact ⟨W', g, f', hW', hg, hqR _ _ _ h'⟩
    | refl x =>
      intro W f hW a b ha hb
      obtain ⟨W', g, f', hW', hg, h'⟩ := hF.exists_map_eq f hW a b (ha.trans hb.symm)
      exact ⟨W', g, f', hW', hg, congrArg _ h'⟩
    | symm x y _ ih =>
      intro W f hW a b ha hb
      obtain ⟨W', g, f', hW', hg, h'⟩ := ih W f hW b a hb ha
      exact ⟨W', g, f', hW', hg, h'.symm⟩
    | trans x z y _ _ ih₁ ih₂ =>
      intro W f hW a b ha hb
      obtain ⟨W₁, f₁, c, hW₁, hc⟩ := hF.exists_preimage X z
      obtain ⟨S, g₁, g₂, hW₂, hg₁, hg₂⟩ := exists_cover₂ hW hW₁ f f₁
      obtain ⟨W₃, g₃, f₃, hW₃, hg₃, h₁⟩ := ih₁ S.diagram S.incl hW₂ (F.map g₁ a) (F.map g₂ c)
        (by rw [← Functor.map_comp_apply, hg₁, ha])
        (by rw [← Functor.map_comp_apply, hg₂, hc])
      obtain ⟨W₄, g₄, f₄, hW₄, hg₄, h₂⟩ := ih₂ W₃ f₃ hW₃ (F.map g₃ (F.map g₂ c))
        (F.map g₃ (F.map g₁ b))
        (by rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hg₃, hg₂, hc])
        (by rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hg₃, hg₁, hb])
      refine ⟨W₄, g₁ ≫ g₃ ≫ g₄, f₄, hW₄, by
        rw [Category.assoc, Category.assoc, hg₄, hg₃, hg₁], ?_⟩
      simp only [Functor.map_comp_apply]
      rw [← h₂, NatTrans.naturality_apply, h₁, ← NatTrans.naturality_apply]

/-- A part cut out by a supported predicate of a construction with countable support has
countable support. -/
theorem IsCountablySupported.of_injective (hF : IsCountablySupported F) (ι : G ⟶ F)
    (hι : ∀ X, Function.Injective (ι.app X)) {P : ∀ X, F.obj X → Prop} (hP : IsSupportedPred P)
    (hGP : ∀ X a, P X a ↔ a ∈ Set.range (ι.app X)) : IsCountablySupported G where
  exists_preimage X a := by
    obtain ⟨W, f, b, hW, hb⟩ := hF.exists_preimage X (ι.app X a)
    obtain ⟨W', g, f', hW', hg, h'⟩ := hP.exists_stage f hW b
      (hb ▸ (hGP X _).2 ⟨a, rfl⟩)
    obtain ⟨c, hc⟩ := (hGP W' _).1 h'
    refine ⟨W', f', c, hW', hι X ?_⟩
    rw [NatTrans.naturality_apply, hc, ← Functor.map_comp_apply, hg, hb]
  exists_map_eq {W X} f hW a b h := by
    obtain ⟨W', g, f', hW', hg, h'⟩ := hF.exists_map_eq f hW (ι.app W a) (ι.app W b)
      (by rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h])
    refine ⟨W', g, f', hW', hg, hι W' ?_⟩
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h']

/-- A countable family of supported predicates holds jointly as a supported predicate. -/
theorem IsSupportedPred.forall_ {ι : Type*} [Countable ι] {P : ι → ∀ X, F.obj X → Prop}
    (hP : ∀ i, IsSupportedPred (P i)) : IsSupportedPred fun X a ↦ ∀ i, P i X a where
  map f _ h i := (hP i).map f (h i)
  exists_stage {W X} f hW a h := by
    choose W₁ g₁ f₁ hW₁ hg₁ h₁ using fun i ↦ (hP i).exists_stage f hW a (h i)
    obtain ⟨S₁, g, hS₁, hg⟩ := exists_common_cover hW₁ f₁
    obtain ⟨S, v, w, hS, hv, hw⟩ := exists_cover₂ hW hS₁ f S₁.incl
    refine ⟨S.diagram, v, S.incl, hS, hv, fun i ↦ ?_⟩
    have e : g₁ i ≫ g i ≫ w = v := S.incl_cancel (by
      rw [Category.assoc, Category.assoc, hw, hg i, hg₁ i, hv])
    rw [← e, Functor.map_comp_apply]
    exact (hP i).map _ (h₁ i)

/-- A ternary supported predicate, quantified in the middle, with a natural third entry. -/
theorem IsSupportedPred.exists_snd (hF : IsCountablySupported F)
    {C : ∀ X, F.obj X × F.obj X × F.obj X → Prop}
    (hC : IsSupportedPred (F := FunctorToTypes.prod F (FunctorToTypes.prod F F)) C)
    (k : ∀ X, F.obj X → F.obj X)
    (hk : ∀ {X X' : (D ⥤ SSet.{u})} (f : X ⟶ X') (a : F.obj X),
      k X' (F.map f a) = F.map f (k X a)) :
    IsSupportedPred (F := F) fun X a ↦ ∃ b, C X (a, b, k X a) :=
  IsSupportedPred.exists_ hF (fun X a b ↦ C X (a, b, k X a))
    (hC.comap (F := FunctorToTypes.prod F F) (fun X p ↦ (p.1, p.2, k X p.1))
      fun f p ↦ Prod.ext rfl (Prod.ext rfl (hk f p.1)))

/-- A ternary supported predicate, quantified in front, with a natural third entry. -/
theorem IsSupportedPred.exists_fst (hF : IsCountablySupported F)
    {C : ∀ X, F.obj X × F.obj X × F.obj X → Prop}
    (hC : IsSupportedPred (F := FunctorToTypes.prod F (FunctorToTypes.prod F F)) C)
    (k : ∀ X, F.obj X → F.obj X)
    (hk : ∀ {X X' : (D ⥤ SSet.{u})} (f : X ⟶ X') (a : F.obj X),
      k X' (F.map f a) = F.map f (k X a)) :
    IsSupportedPred (F := F) fun X a ↦ ∃ b, C X (b, a, k X a) :=
  IsSupportedPred.exists_ hF (fun X a b ↦ C X (b, a, k X a))
    (hC.comap (F := FunctorToTypes.prod F F) (fun X p ↦ (p.2, p.1, k X p.1))
      fun f p ↦ Prod.ext rfl (Prod.ext rfl (hk f p.1)))

end General

section Arrows

variable (L : (D ⥤ SSet.{u}) ⥤ SimplicialObject SSet.{u})

/-- A level of a construction of simplicial spaces. -/
abbrev levelAt (n : SimplexCategoryᵒᵖ) : (D ⥤ SSet.{u}) ⥤ SSet.{u} :=
  L ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj n

/-- The vertices of level `n`. -/
abbrev vertexMap (n : ℕ) (i : Fin (n + 1)) : levelAt L (op ⦋n⦌) ⟶ levelAt L (op ⦋0⦌) :=
  Functor.whiskerLeft L
    ((evaluation SimplexCategoryᵒᵖ SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op)

/-- The end points of the arrows. -/
abbrev endsMap : levelAt L (op ⦋1⦌) ⟶ levelAt L (op ⦋0⦌) ⊗ levelAt L (op ⦋0⦌) :=
  lift (vertexMap L 1 0) (vertexMap L 1 1)

/-- The corners of the triangles. -/
abbrev cornersMap :
    levelAt L (op ⦋2⦌) ⟶ levelAt L (op ⦋0⦌) ⊗ (levelAt L (op ⦋0⦌) ⊗ levelAt L (op ⦋0⦌)) :=
  lift (vertexMap L 2 0) (lift (vertexMap L 2 1) (vertexMap L 2 2))

/-- The points of the spaces of arrows. -/
abbrev arrowPoints : (D ⥤ SSet.{u}) ⥤ Type u :=
  fibres (endsMap L) ⋙ coyoneda.obj (op (Δ[0] : SSet.{u}))

/-- The arrows of the homotopy category of `L X`, as a construction in `X`. -/
def hoArrows : (D ⥤ SSet.{u}) ⥤ Type u where
  obj X := HoArrow (L.obj X)
  map f := ↾HoArrow.map (L.map f)
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun u ↦ ?_
    obtain ⟨x, y, c⟩ := (u : HoArrow (L.obj X))
    show HoArrow.map (L.map (𝟙 X)) ⟨x, y, c⟩ = _
    rw [L.map_id]
    have e : ((𝟙 (L.obj X) : L.obj X ⟶ L.obj X).app (op ⦋0⦌) ⊗ₘ
        (𝟙 (L.obj X) : L.obj X ⟶ L.obj X).app (op ⦋0⦌)) = 𝟙 _ := id_tensorHom_id _ _
    have h : mapSpace.map (𝟙 (L.obj X)) x y = 𝟙 _ := by
      refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      · exact ((hoPullback.map_fst ..).trans (Category.comp_id _)).trans (Category.id_comp _).symm
      · refine (hoPullback.map_path ..).trans ?_
        rw [e, CategoryTheory.Functor.map_id]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
    show (⟨x, y, SSet.mapπ₀ (mapSpace.map (𝟙 (L.obj X)) x y) c⟩ : HoArrow (L.obj X)) = ⟨x, y, c⟩
    rw [h, SSet.mapπ₀_id_apply]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun u ↦ ?_
    show HoArrow.map (L.map (f ≫ g)) u = _
    rw [L.map_comp, ← HoArrow.map_map]
    rfl

/-- Maps act on identity arrows through the end points. -/
theorem map_id_end {X X' : (D ⥤ SSet.{u})} (f : X ⟶ X')
    (x : ((L.obj X) _⦋0⦌) _⦋0⦌) :
    (HoArrow.id (((L.map f).app (op ⦋0⦌)).app (op ⦋0⦌) x) : HoArrow (L.obj X')) =
      (hoArrows L).map f (HoArrow.id x) :=
  (HoArrow.map_id_arrow (L.map f) x).symm

variable {L} {X : (D ⥤ SSet.{u})}

/-- The inclusion of a space of arrows into the fibres of the end point map. -/
abbrev ofEnds (x y : ((L.obj X) _⦋0⦌) _⦋0⦌) :
    mapSpace (L.obj X) x y ⟶ (fibres (endsMap L)).obj X :=
  toFibres (endsMap L) (lift (SSet.const x) (SSet.const y))

/-- The first end point of a point of an arrow space. -/
def pointSource (s : (arrowPoints L).obj X) : ((L.obj X) _⦋0⦌) _⦋0⦌ :=
  SSet.yonedaEquiv ((s ≫ fibresBase (endsMap L) X) ≫ fst _ _)

/-- The second end point of a point of an arrow space. -/
def pointTarget (s : (arrowPoints L).obj X) : ((L.obj X) _⦋0⦌) _⦋0⦌ :=
  SSet.yonedaEquiv ((s ≫ fibresBase (endsMap L) X) ≫ snd _ _)

/-- A point lies over its end points. -/
theorem comp_fibresBase (s : (arrowPoints L).obj X) :
    s ≫ fibresBase (endsMap L) X =
      𝟙 _ ≫ lift (SSet.const (pointSource s)) (SSet.const (pointTarget s)) := by
  rw [Category.id_comp]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (eq_const_yonedaEquiv _).trans (lift_fst _ _).symm
  · exact (eq_const_yonedaEquiv _).trans (lift_snd _ _).symm

/-- The arrow of a point. -/
def pointArrow (s : (arrowPoints L).obj X) : HoArrow (L.obj X) :=
  ⟨pointSource s, pointTarget s, SSet.π₀.mk
    (SSet.yonedaEquiv (ofFibres (endsMap L) s (𝟙 _) (comp_fibresBase s)))⟩

/-- The arrow of a point of one space of arrows is its class. -/
theorem pointArrow_comp {x y : ((L.obj X) _⦋0⦌) _⦋0⦌}
    (p : (Δ[0] : SSet.{u}) ⟶ mapSpace (L.obj X) x y) :
    pointArrow (L := L) (X := X) (p ≫ ofEnds x y) =
      ⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv p)⟩ := by
  have key : ∀ (s : (arrowPoints L).obj X) (p : (Δ[0] : SSet.{u}) ⟶ mapSpace (L.obj X) x y),
      s = p ≫ ofEnds x y → pointArrow s = ⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv p)⟩ := by
    intro s p hs
    have hp : p ≫ hoPullback.snd _ _ = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have hb : s ≫ fibresBase (endsMap L) X = lift (SSet.const x) (SSet.const y) := by
      rw [hs]
      exact (comp_toFibres_base (endsMap L) p).trans
        ((congrArg (· ≫ _) hp).trans (Category.id_comp _))
    obtain rfl : pointSource s = x := by
      exact (congrArg (fun q ↦ SSet.yonedaEquiv (q ≫ fst _ _)) hb).trans
        ((congrArg SSet.yonedaEquiv (lift_fst _ _)).trans (SSet.yonedaEquiv_const _))
    obtain rfl : pointTarget s = y := by
      exact (congrArg (fun q ↦ SSet.yonedaEquiv (q ≫ snd _ _)) hb).trans
        ((congrArg SSet.yonedaEquiv (lift_snd _ _)).trans (SSet.yonedaEquiv_const _))
    have : ofFibres (endsMap L) s (𝟙 _) (comp_fibresBase s) = p :=
      toFibres_cancel _ ((ofFibres_comp _ _ _ _).trans hs)
    rw [pointArrow, this]
  exact key _ p rfl

/-- Every point is one of some space of arrows. -/
theorem exists_eq_comp_ofEnds (s : (arrowPoints L).obj X) :
    ∃ (x y : ((L.obj X) _⦋0⦌) _⦋0⦌) (p : (Δ[0] : SSet.{u}) ⟶ mapSpace (L.obj X) x y),
      s = p ≫ ofEnds x y :=
  ⟨_, _, _, (ofFibres_comp (endsMap L) s (𝟙 _) (comp_fibresBase s)).symm⟩

/-- The arrow of a point is natural. -/
theorem map_pointArrow {X' : (D ⥤ SSet.{u})} (f : X ⟶ X')
    (s : (arrowPoints L).obj X) :
    HoArrow.map (L.map f) (pointArrow s) = pointArrow ((arrowPoints L).map f s) := by
  obtain ⟨x, y, p, rfl⟩ := exists_eq_comp_ofEnds s
  have h : (arrowPoints L).map f (p ≫ ofEnds x y) =
      (p ≫ mapSpace.map (L.map f) x y) ≫ ofEnds _ _ := by
    show (p ≫ ofEnds x y) ≫ (fibres (endsMap L)).map f = _
    rw [Category.assoc, Category.assoc]
    exact congrArg (p ≫ ·) (map_comp_toFibres (endsMap L) f _ _).symm
  rw [h, pointArrow_comp, pointArrow_comp]
  show (⟨_, _, SSet.mapπ₀ _ _⟩ : HoArrow (L.obj X')) = _
  rw [SSet.mapπ₀_mk, SSet.yonedaEquiv_comp]

variable (L)

/-- The arrow of a point, as a natural map. -/
def toHoArrows : arrowPoints L ⟶ hoArrows L where
  app _ := ↾pointArrow
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun s ↦ (map_pointArrow f s).symm

/-- Two points are joined by a path of points over the same end points. -/
def IsPathJoined (X : (D ⥤ SSet.{u})) (s t : (arrowPoints L).obj X) : Prop :=
  ∃ (e : (Δ[1] : SSet.{u}) ⟶ (fibres (endsMap L)).obj X)
    (z : (Δ[0] : SSet.{u}) ⟶ (levelAt L (op ⦋0⦌) ⊗ levelAt L (op ⦋0⦌)).obj X),
    SSet.stdSimplex.δ 1 ≫ e = s ∧ SSet.stdSimplex.δ 0 ≫ e = t ∧
      e ≫ fibresBase (endsMap L) X = SSet.stdSimplex.isTerminalObj₀.from _ ≫ z

/-- Points joined by such a path give the same arrow. -/
theorem pointArrow_eq_of_isPathJoined {s t : (arrowPoints L).obj X}
    (h : IsPathJoined L X s t) : pointArrow s = pointArrow t := by
  obtain ⟨e, z, rfl, rfl, he⟩ := h
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = lift (SSet.const x) (SSet.const y) :=
    ⟨_, _, CartesianMonoidalCategory.hom_ext _ _
      ((eq_const_yonedaEquiv (z ≫ fst _ _)).trans (lift_fst _ _).symm)
      ((eq_const_yonedaEquiv (z ≫ snd _ _)).trans (lift_snd _ _).symm)⟩
  let q : (Δ[1] : SSet.{u}) ⟶ mapSpace (L.obj X) x y := ofFibres (endsMap L) e _ he
  have hq : q ≫ ofEnds x y = e := ofFibres_comp _ _ _ _
  rw [← hq, ← Category.assoc, ← Category.assoc, pointArrow_comp, pointArrow_comp]
  have : SSet.π₀.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ q)) =
      SSet.π₀.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ q)) := by
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact SSet.π₀.sound (SSet.Edge.mk' (SSet.yonedaEquiv q))
  rw [this]

/-- Points with the same arrow are joined by a chain of such paths. -/
theorem eqvGen_isPathJoined {s t : (arrowPoints L).obj X} (h : pointArrow s = pointArrow t) :
    Relation.EqvGen (IsPathJoined L X) s t := by
  obtain ⟨x, y, p, rfl⟩ := exists_eq_comp_ofEnds s
  obtain ⟨x', y', p', rfl⟩ := exists_eq_comp_ofEnds t
  rw [pointArrow_comp, pointArrow_comp] at h
  cases (congrArg Sigma.fst h : x = x')
  have h' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  cases (congrArg Sigma.fst h' : y = y')
  have hc := (SSet.π₀.mk_eq_mk_iff _ _).1 (eq_of_heq (Sigma.mk.inj_iff.1 h').2)
  suffices ∀ a b : (mapSpace (L.obj X) x y) _⦋0⦌, Relation.EqvGen SSet.π₀Rel a b →
      Relation.EqvGen (IsPathJoined L X) (SSet.yonedaEquiv.symm a ≫ ofEnds x y)
        (SSet.yonedaEquiv.symm b ≫ ofEnds x y) by
    simpa using this _ _ hc
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    refine .rel _ _ ⟨SSet.yonedaEquiv.symm e.edge ≫ ofEnds x y,
      lift (SSet.const x) (SSet.const y), ?_, ?_, ?_⟩
    · rw [← Category.assoc]
      congr 1
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e.src_eq
    · rw [← Category.assoc]
      congr 1
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e.tgt_eq
    · exact (comp_toFibres_base (endsMap L) _).trans
        (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

variable {L} (hL : ∀ n, IsCountablySupportedSpace (levelAt L n))
include hL

/-- **The arrows of the homotopy category have countable support.** -/
theorem isCountablySupported_hoArrows : IsCountablySupported (hoArrows L) := by
  let Z := levelAt L (op ⦋0⦌) ⊗ levelAt L (op ⦋0⦌)
  have hZ : IsCountablySupportedSpace Z := (hL _).tensor (hL _)
  have hT : IsCountablySupportedSpace (fibres (endsMap L)) :=
    .hoPullback _ _ (hL _) hZ hZ
  have h₀ := hT.hom (Δ[0] : SSet.{u}) (countable_stdSimplex_obj ⦋0⦌)
  refine IsCountablySupported.of_surjective h₀ (toHoArrows L) (fun X u ↦ ?_) (IsPathJoined L)
    ?_ (fun X a b h ↦ pointArrow_eq_of_isPathJoined L h) fun X a b h ↦ eqvGen_isPathJoined L h
  · obtain ⟨x, y, c⟩ := (u : HoArrow (L.obj X))
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨SSet.yonedaEquiv.symm p ≫ ofEnds x y,
      (pointArrow_comp _).trans (by rw [Equiv.apply_symm_apply])⟩
  let H₀ := arrowPoints L
  let H₁ := fibres (endsMap L) ⋙ coyoneda.obj (op (Δ[1] : SSet.{u}))
  let H₂ := Z ⋙ coyoneda.obj (op (Δ[0] : SSet.{u}))
  let P₁ := FunctorToTypes.prod (FunctorToTypes.prod H₀ H₀) H₁
  let P₂ := FunctorToTypes.prod P₁ H₂
  refine IsSupportedPred.exists_ (hT.hom (Δ[1] : SSet.{u}) (countable_stdSimplex_obj ⦋1⦌)) _ ?_
  refine IsSupportedPred.exists_ (hZ.hom (Δ[0] : SSet.{u}) (countable_stdSimplex_obj ⦋0⦌)) _ ?_
  refine (IsSupportedPred.eq (F := P₂) h₀ (fun X p ↦ SSet.stdSimplex.δ 1 ≫ p.1.2)
    (fun X p ↦ p.1.1.1) (fun f p ↦ (Category.assoc _ _ _).symm) fun f p ↦ rfl).and
    ((IsSupportedPred.eq (F := P₂) h₀ (fun X p ↦ SSet.stdSimplex.δ 0 ≫ p.1.2)
      (fun X p ↦ p.1.1.2) (fun f p ↦ (Category.assoc _ _ _).symm) fun f p ↦ rfl).and
    (IsSupportedPred.eq (F := P₂) (hZ.hom (Δ[1] : SSet.{u}) (countable_stdSimplex_obj ⦋1⦌))
      (fun X p ↦ p.1.2 ≫ fibresBase (endsMap L) X)
      (fun X p ↦ SSet.stdSimplex.isTerminalObj₀.from _ ≫ p.2) (fun {X X'} f p ↦ ?_)
      fun f p ↦ (Category.assoc _ _ _).symm))
  show (p.1.2 ≫ (fibres (endsMap L)).map f) ≫ fibresBase (endsMap L) X' =
    (p.1.2 ≫ fibresBase (endsMap L) X) ≫ Z.map f
  rw [Category.assoc, Category.assoc, map_fibresBase]

/-- A composition relation comes from one on a countable diagram. -/
theorem exists_preimage_isComposite {u v w : HoArrow (L.obj X)}
    (h : HoArrow.IsComposite u v w) :
    ∃ (W : (D ⥤ SSet.{u})) (f : W ⟶ X) (u' v' w' : HoArrow (L.obj W)),
      IsCountableDiagram W ∧ HoArrow.IsComposite u' v' w' ∧ u'.map (L.map f) = u ∧
        v'.map (L.map f) = v ∧ w'.map (L.map f) = w := by
  obtain ⟨x, y, z, c₁, c₂, c₃, ⟨t, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h
  have hZ : IsCountablySupportedSpace
      (levelAt L (op ⦋0⦌) ⊗ (levelAt L (op ⦋0⦌) ⊗ levelAt L (op ⦋0⦌))) :=
    (hL _).tensor ((hL _).tensor (hL _))
  obtain ⟨W, f, b, hg, t', hW, ht'⟩ := exists_preimage_fibre (cornersMap L) (hL _) hZ
    (z := lift (SSet.const x) (lift (SSet.const y) (SSet.const z))) (SSet.yonedaEquiv.symm t)
  obtain ⟨x', y', z', rfl⟩ : ∃ x' y' z',
      b = lift (SSet.const x') (lift (SSet.const y') (SSet.const z')) :=
    ⟨_, _, _, CartesianMonoidalCategory.hom_ext _ _
      ((eq_const_yonedaEquiv (b ≫ fst _ _)).trans (lift_fst _ _).symm)
      ((CartesianMonoidalCategory.hom_ext _ _
        ((eq_const_yonedaEquiv ((b ≫ snd _ _) ≫ fst _ _)).trans (lift_fst _ _).symm)
        ((eq_const_yonedaEquiv ((b ≫ snd _ _) ≫ snd _ _)).trans (lift_snd _ _).symm)).trans
        (lift_snd _ _).symm)⟩
  obtain ⟨rfl, rfl, rfl⟩ := lift_const₃_ext
    ((lift_const₃_map ((L.map f).app (op ⦋0⦌)) x' y' z').symm.trans
      (hg.trans (Category.id_comp _)))
  have ht : (compSpace.map (L.map f) x' y' z').app (op ⦋0⦌) (SSet.yonedaEquiv t') = t :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv ht').trans (Equiv.apply_symm_apply _ _))
  refine ⟨W, f, _, _, _, hW,
    ⟨x', y', z', _, _, _, ⟨SSet.yonedaEquiv t', rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩ <;>
    subst ht <;> show (⟨_, _, SSet.mapπ₀ _ (SSet.π₀.mk _)⟩ : HoArrow (L.obj X)) = _ <;>
    rw [SSet.mapπ₀_mk]
  · exact congrArg (fun q ↦ (⟨_, _, SSet.π₀.mk q⟩ : HoArrow (L.obj X))) (congrArg
      (fun g ↦ g.app (op ⦋0⦌) (SSet.yonedaEquiv t')) (compSpace.map_first (L.map f) x' y' z')).symm
  · exact congrArg (fun q ↦ (⟨_, _, SSet.π₀.mk q⟩ : HoArrow (L.obj X))) (congrArg
      (fun g ↦ g.app (op ⦋0⦌) (SSet.yonedaEquiv t')) (compSpace.map_second (L.map f) x' y' z')).symm
  · exact congrArg (fun q ↦ (⟨_, _, SSet.π₀.mk q⟩ : HoArrow (L.obj X))) (congrArg
      (fun g ↦ g.app (op ⦋0⦌) (SSet.yonedaEquiv t'))
        (compSpace.map_composite (L.map f) x' y' z')).symm

/-- **Composition in the homotopy category is a supported predicate.** -/
theorem isSupportedPred_isComposite :
    IsSupportedPred
      (F := FunctorToTypes.prod (hoArrows L) (FunctorToTypes.prod (hoArrows L) (hoArrows L)))
      fun X a ↦ HoArrow.IsComposite (X := L.obj X) a.1 a.2.1 a.2.2 where
  map f a h := h.map (L.map f)
  exists_stage {W X} f hW a h := by
    obtain ⟨W₁, f₁, u, v, w, hW₁, h₁, hu, hv, hw⟩ := exists_preimage_isComposite hL h
    obtain ⟨S, g, g₁, hW₂, rfl, rfl⟩ := exists_cover₂ hW hW₁ f f₁
    let H := FunctorToTypes.prod (hoArrows L) (FunctorToTypes.prod (hoArrows L) (hoArrows L))
    have hH : IsCountablySupported H := (isCountablySupported_hoArrows hL).prod
      ((isCountablySupported_hoArrows hL).prod (isCountablySupported_hoArrows hL))
    obtain ⟨W₃, g₃, f₃, hW₃, hg₃, he⟩ := hH.exists_map_eq S.incl hW₂ (H.map g₁ (u, v, w))
      (H.map g a) ((Functor.map_comp_apply H g₁ S.incl _).symm.trans
        ((Prod.ext hu (Prod.ext hv hw) : H.map (g₁ ≫ S.incl) (u, v, w) = H.map (g ≫ S.incl) a).trans
          (Functor.map_comp_apply H g S.incl a)))
    refine ⟨W₃, g ≫ g₃, f₃, hW₃, by rw [Category.assoc, hg₃], ?_⟩
    have e : H.map (g₁ ≫ g₃) (u, v, w) = H.map (g ≫ g₃) a := by
      exact (Functor.map_comp_apply H g₁ g₃ _).trans
        (he.trans (Functor.map_comp_apply H g g₃ a).symm)
    rw [← e]
    exact h₁.map (L.map (g₁ ≫ g₃))

/-- **Invertibility in the homotopy category is a supported predicate.** -/
theorem isSupportedPred_isIso :
    IsSupportedPred (F := hoArrows L) fun X u ↦ HoArrow.IsIso (X := L.obj X) u :=
  (IsSupportedPred.exists_snd (isCountablySupported_hoArrows hL)
      (isSupportedPred_isComposite hL) (fun _ u ↦ HoArrow.id u.src)
      fun f u ↦ map_id_end L f u.src).and
    (IsSupportedPred.exists_fst (isCountablySupported_hoArrows hL)
      (isSupportedPred_isComposite hL) (fun _ u ↦ HoArrow.id u.tgt)
      fun f u ↦ map_id_end L f u.tgt)

/-- **Invertibility of an arrow is a supported predicate.** -/
theorem isSupportedPred_isInvertible :
    IsSupportedPred (F := levelAt L (op ⦋1⦌) ⋙ (evaluation _ _).obj (op ⦋0⦌))
      fun X e ↦ IsInvertible (L.obj X) e := by
  have := (isSupportedPred_isIso hL).comap
    (F := levelAt L (op ⦋1⦌) ⋙ (evaluation _ _).obj (op ⦋0⦌))
    (fun X e ↦ HoArrow.ofEdge (X := L.obj X) e)
    fun f e ↦ (HoArrow.map_ofEdge (L.map f) e).symm
  simpa only [HoArrow.isIso_ofEdge_iff] using this

omit hL

variable (L)

/-- The space of invertible arrows of `L X`, as a construction in `X`. -/
def invArrows : (D ⥤ SSet.{u}) ⥤ SSet.{u} where
  obj X := (invSpace (L.obj X) : SSet.{u})
  map {X X'} f := SSet.Subcomplex.lift ((invSpace (L.obj X)).ι ≫ (L.map f).app (op ⦋1⦌))
    (range_le_invSpace _ fun t ↦ IsInvertible.map (L.map f) (by
      show IsInvertible (L.obj X) t.1
      simpa using t.2 0))
  map_id X := (cancel_mono (invSpace (L.obj X)).ι).1 (by simp)
  map_comp f g := (cancel_mono (invSpace _).ι).1 (by simp)

/-- The identity arrows, as a natural map to the invertible ones. -/
def toInvArrows : levelAt L (op ⦋0⦌) ⟶ invArrows L where
  app X := toInvSpace (L.obj X)
  naturality X X' f := (cancel_mono (invSpace (L.obj X')).ι).1 (by
    simp only [invArrows, Category.assoc, toInvSpace_ι, SSet.Subcomplex.lift_ι,
      toInvSpace_ι_assoc]
    exact (L.map f).naturality (SimplexCategory.σ 0).op |>.symm)

variable {L}

/-- **The space of invertible arrows has countable support.** -/
theorem isCountablySupportedSpace_invArrows
    (hL : ∀ n, IsCountablySupportedSpace (levelAt L n)) :
    IsCountablySupportedSpace (invArrows L) := fun m ↦
  IsCountablySupported.of_injective (hL (op ⦋1⦌) m)
    { app := fun X ↦ ↾fun s ↦ s.1
      naturality := fun _ _ _ ↦ rfl }
    (fun X ↦ Subtype.val_injective)
    (IsSupportedPred.forall_ fun i ↦ (isSupportedPred_isInvertible hL).comap
      (F := levelAt L (op ⦋1⦌) ⋙ (evaluation _ _).obj m)
      (fun X s ↦ ((L.obj X) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ m.unop i).op s)
      fun f s ↦ (NatTrans.naturality_apply ((L.map f).app (op ⦋1⦌)) _ s).symm)
    fun X a ↦ ⟨fun h ↦ ⟨⟨a, h⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact b.2⟩

end Arrows

end CobordismLurie.AnyUniverse
