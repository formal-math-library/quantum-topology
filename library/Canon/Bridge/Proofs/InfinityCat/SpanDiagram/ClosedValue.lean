import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.KernelEdges
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.OperadLift
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.StrictDescent
import Canon.InfinityCat.PrLModules
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.RightAdjointValueRetract
import Canon.Lemmas.InfinityCat.SpanDiagram.Insertion

/-!
# Values at closed correspondences

Let correspondences of tuples map to a quasicategory over pointed finite sets, read in
infinity-categories by pulling forward and pushing backward.  The object of a correspondence with
one position is compared with that of the units by its unique map from the units.  If a map on the
simplices of a simplicial set is descended from correspondences, then along an edge over `⟨1⟩`
with units at both ends an object that is `v` of the units goes to the value of the right adjoint
of the map out of the units at the middle of the correspondence: for sheaves, the pushforward of
the pullback.

## Main results

* `InfinityCat.spanDiagramsOver.vertexIso_edge`: one correspondence.
* `InfinityCat.spanDiagramsOver.exists_conjugate_pushPull`: the descended map.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open SSet.Truncated.HomotopyCategory (homMk homMk_comp_homMk)

noncomputable section

namespace InfinityCat

/-- A universal arrow represents, in the homotopy category, the arrows from the values of the map
to its end. -/
theorem IsHomUniversal.nonempty_representableBy {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {f : C ⟶ D} {c : C _⦋0⦌} {d : D _⦋0⦌} {α : Edge (f.app _ c) d}
    (h : IsHomUniversal f α) :
    Nonempty (((hoFunctor.map f).toFunctor.op ⋙ yoneda.obj (hoObj d)).RepresentableBy
      (hoObj c)) := by
  let G := SSet.Truncated.mapHomotopyCategory ((truncation 2).map f)
  let a := homMk α.toTruncated
  have hb : ∀ X, Function.Bijective
      fun g : X ⟶ SSet.Truncated.HomotopyCategory.mk c => G.map g ≫ a := by
    intro X
    obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective X
    exact h x
  exact ⟨{ homEquiv := fun {X} => Equiv.ofBijective _ (hb X)
           homEquiv_comp := fun f g =>
             (congrArg (· ≫ a) (G.map_comp f g)).trans (Category.assoc _ _ _) }⟩

/-- A value of a right adjoint of `a ≫ b`, for `a` an equivalence, is carried by `a` to the
values of right adjoints of `b`. -/
theorem vertexIso_app_of_representableBy {A B D : SSet.{u}} [Quasicategory B] [Quasicategory D]
    {a : A ⟶ B} (ha : IsEquivalence a) {b : B ⟶ D} {d : D _⦋0⦌} {w : A _⦋0⦌} {c : B _⦋0⦌}
    {α : Edge (b.app _ c) d} (hα : IsHomUniversal b α)
    (hw : Nonempty (((hoFunctor.map (a ≫ b)).toFunctor.op ⋙ yoneda.obj (hoObj d)).RepresentableBy
      (hoObj w))) :
    B.VertexIso c (a.app _ w) := by
  obtain ⟨e⟩ := hw
  obtain ⟨e'⟩ := hα.nonempty_representableBy
  have := isEquivalence_hoFunctor_map ha
  obtain ⟨r⟩ := Functor.RepresentableBy.nonempty_of_square (A := (hoFunctor.map a).toFunctor)
    (B := 𝟭 _) (G' := (hoFunctor.map b).toFunctor)
    (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp a b)).symm ≪≫
      (Functor.rightUnitor _).symm) e
  exact ⟨e'.uniqueUpToIso r⟩

/-- An equivalence reflects equivalences of objects. -/
theorem IsEquivalence.vertexIso_of_map {C D : SSet.{u}} {f : C ⟶ D} (hf : IsEquivalence f)
    {c c' : C _⦋0⦌} (h : D.VertexIso (f.app _ c) (f.app _ c')) : C.VertexIso c c' := by
  have := isEquivalence_hoFunctor_map hf
  obtain ⟨j⟩ := h
  exact ⟨(hoFunctor.map f).toFunctor.preimageIso j⟩

namespace CatTransfer

variable {S : SSet.{u + 1}} [Quasicategory S] (Γ : S ⟶ CatInfty.{u})

/-- The functors of a triangle of the homotopy category, at an object. -/
theorem vertexIso_of_homMk_eq {x y z : S _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (h : homMk a.toTruncated ≫ homMk b.toTruncated = homMk c.toTruncated)
    (v : (CatInfty.obj (Γ.app _ x)).obj _⦋0⦌) :
    (CatInfty.obj (Γ.app _ z)).obj.VertexIso ((CatInfty.functor (c.map Γ)).hom.app _ v)
      ((CatInfty.functor (b.map Γ)).hom.app _ ((CatInfty.functor (a.map Γ)).hom.app _ v)) := by
  have : Quasicategory (CatInfty.obj (Γ.app _ x)).obj := (CatInfty.obj (Γ.app _ x)).property
  have : Quasicategory (CatInfty.obj (Γ.app _ z)).obj := (CatInfty.obj (Γ.app _ z)).property
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 h
  exact vertexIso_app_of_areNaturallyEquivalent
    (areNaturallyEquivalent_functor_compStruct (s.map Γ)) v

end CatTransfer

/-- An invertible map between pointed sets with one point is the identity. -/
theorem FinPtd.eq_eqToHom_of_isIso {a b : FinPtd.{u + 1}} (ha : a = FinPtd.of 1)
    (hb : b = FinPtd.of 1) (f : a ⟶ b) (hf : IsIso f) : f = eqToHom (ha.trans hb.symm) := by
  subst ha hb
  obtain ⟨g, hg, -⟩ := hf
  refine funext fun i => ?_
  obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 (congrFun hg i :)
  obtain rfl : j = i := Subsingleton.elim (α := Fin 1) _ _
  exact hj

namespace PointedTuple

variable {C : Type (u + 1)} [Category.{u} C] {one : C} (hone : IsTerminal one)

include hone in
/-- Maps from the units on one position that are invertible on positions agree. -/
theorem hom_units_ext {P : PointedTuple C} {f g : unitsObj one (FinPtd.of.{u + 1} 1) ⟶ P}
    (hf : IsIso (toFinPtd.map f)) (hg : IsIso (toFinPtd.map g)) : f = g := by
  obtain ⟨β, -, hβf⟩ := hf
  obtain ⟨γ, hgγ, -⟩ := hg
  refine Hom.ext' (funext fun i => ?_) fun i j _ _ => hone.hom_ext _ _
  obtain ⟨j', hj', -⟩ := Option.bind_eq_some_iff.1 (congrFun hgγ i :)
  obtain ⟨i', hi', hi''⟩ := Option.bind_eq_some_iff.1 (congrFun hβf j' :)
  obtain rfl : i' = i := Subsingleton.elim (α := Fin 1) _ _
  exact (show toFinPtd.map f i' = toFinPtd.map g i' from hi''.trans hj'.symm)

include hone in
/-- There is a map from the units to every tuple with one position. -/
theorem exists_hom_units {P : PointedTuple C} (h : P.index = FinPtd.of.{u + 1} 1) :
    ∃ f : unitsObj one (FinPtd.of.{u + 1} 1) ⟶ P, IsIso (toFinPtd.map f) := by
  obtain ⟨a, o⟩ := P
  subst h
  exact ⟨{ index := some, map := fun _ j _ => hone.from (o j) },
    (inferInstance : IsIso (𝟙 (FinPtd.of.{u + 1} 1)))⟩

end PointedTuple

namespace spanDiagramsOver

open PointedTuple SpanShape

variable {C : Type (u + 1)} [Category.{u} C] {one : C} (hone : IsTerminal one)
  {F : PointedTuple C ⥤ SSet.{u}} (hF : ∀ X, Quasicategory (F.obj X))
  (hright : ∀ {X Y : PointedTuple C} (b : X ⟶ Y), IsIso (toFinPtd.map b) →
    HasTerminalArrows (F.map b) →
    ∃ (G : F.obj Y ⟶ F.obj X) (ε : F.obj Y ⊗ Δ[1] ⟶ F.obj Y), ι₀ ≫ ε = G ≫ F.map b ∧
      ι₁ ≫ ε = 𝟙 _ ∧ ∀ d, IsTerminalArrow (F.map b) (G.app _ d) (homotopyTrace ε d))
  {Γ : spanDiagramsOver F toFinPtd ⟶ CatInfty.{u}}
  (ν : ∀ x, (CatInfty.obj (Γ.app _ x)).obj ⟶ F.obj (x.1.1.1.obj firstPoint))
  (hν : ∀ x, IsEquivalence (ν x))
  (hval : ∀ {x y : (spanDiagramsOver F toFinPtd) _⦋0⦌} (e : Edge x y)
    {G : F.obj (e.edge.1.1.1.obj span) ⟶ F.obj (e.edge.1.1.1.obj (point 1))}
    {ε : F.obj (e.edge.1.1.1.obj span) ⊗ Δ[1] ⟶ F.obj (e.edge.1.1.1.obj span)},
    ι₀ ≫ ε = G ≫ F.map (e.edge.1.1.1.map (homOfLE point_one_le_span)) → ι₁ ≫ ε = 𝟙 _ →
    (∀ d, IsTerminalArrow (F.map (e.edge.1.1.1.map (homOfLE point_one_le_span)))
      (G.app _ d) (homotopyTrace ε d)) →
    AreNaturallyEquivalent ((CatInfty.functor (e.map Γ)).hom ≫ ν y)
      (ν x ≫ F.map (eqToHom (src_firstPoint e) ≫
        e.edge.1.1.1.map (homOfLE firstPoint_le_span)) ≫ G ≫ F.map (eqToHom (tgt_point e))))

/-- The legs of a correspondence over a degenerate edge are invertible on positions. -/
theorem isIso_toFinPtd_map {x y : (spanDiagramsOver F toFinPtd) _⦋0⦌} (e : Edge x y)
    (he : e.edge.1.2 = NFin.{u + 1}.σ 0 (NFin.pt 1)) {a b : SpanShape.{u} 1} (h : a ≤ b) :
    IsIso (toFinPtd.map (e.edge.1.1.1.map (homOfLE h))) := by
  have hfin : ∀ {i j : Fin 1} (g : i ⟶ j), IsIso g := fun g =>
    ⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have key : ∀ (D : SpanShape.{u} 1 ⥤ PointedTuple C) (c : ComposableArrows FinPtd.{u + 1} 1),
      c = NFin.{u + 1}.σ 0 (NFin.pt 1) → D ⋙ toFinPtd = lastFunctor 1 ⋙ c →
        IsIso ((D ⋙ toFinPtd).map (homOfLE h)) := by
    rintro D _ rfl hD
    rw [Functor.congr_hom hD]
    have : IsIso ((lastFunctor.{u} 1 ⋙ (show ComposableArrows FinPtd.{u + 1} 1 from
        NFin.{u + 1}.σ 0 (NFin.pt 1))).map (homOfLE h)) := by
      have := hfin ((SimplexCategory.toCat.map (SimplexCategory.σ (0 : Fin 1))).toFunctor.map
        ((lastFunctor 1).map (homOfLE h)))
      exact Functor.map_isIso (NFin.pt.{u + 1} 1 : ComposableArrows FinPtd.{u + 1} 0)
        ((SimplexCategory.toCat.map (SimplexCategory.σ (0 : Fin 1))).toFunctor.map
          ((lastFunctor 1).map (homOfLE h)))
    infer_instance
  exact key _ _ he e.edge.2

include hone hF hright hval in
/-- **One correspondence**: from an object that is the image of `v` along the map out of the
units to the image of a value of the right adjoint of the map out of the units at the middle. -/
theorem vertexIso_edge {x y : (spanDiagramsOver F toFinPtd) _⦋0⦌} (e : Edge x y)
    (he : e.edge.1.2 = NFin.{u + 1}.σ 0 (NFin.pt 1))
    {ux : unitsObj one (FinPtd.of.{u + 1} 1) ⟶ x.1.1.1.obj firstPoint}
    (hux : IsIso (toFinPtd.map ux))
    {uy : unitsObj one (FinPtd.of.{u + 1} 1) ⟶ y.1.1.1.obj firstPoint}
    (huy : IsIso (toFinPtd.map uy)) (huy' : IsEquivalence (F.map uy))
    {u : unitsObj one (FinPtd.of.{u + 1} 1) ⟶ e.edge.1.1.1.obj span}
    (hu : IsIso (toFinPtd.map u)) {v w : (F.obj (unitsObj one (FinPtd.of.{u + 1} 1))) _⦋0⦌}
    (hw : Nonempty (((hoFunctor.map (F.map u)).toFunctor.op ⋙
      yoneda.obj (hoObj ((F.map u).app _ v))).RepresentableBy (hoObj w)))
    {z : (CatInfty.obj (Γ.app _ x)).obj _⦋0⦌}
    (hz : (F.obj (x.1.1.1.obj firstPoint)).VertexIso ((ν x).app _ z) ((F.map ux).app _ v)) :
    (F.obj (y.1.1.1.obj firstPoint)).VertexIso
      ((ν y).app _ ((CatInfty.functor (e.map Γ)).hom.app _ z)) ((F.map uy).app _ w) := by
  let b := e.edge.1.1.1.map (homOfLE point_one_le_span)
  let f := eqToHom (src_firstPoint e) ≫ e.edge.1.1.1.map (homOfLE firstPoint_le_span)
  let uy₁ := uy ≫ eqToHom (tgt_point e).symm
  have hex := e.edge.1.1.2.terminal point_one_le_span (x := point 1) rfl
  obtain ⟨G, ε, h₀, h₁, hε⟩ := hright b (isIso_toFinPtd_map e he point_one_le_span) hex
  have := hF (x.1.1.1.obj firstPoint)
  have := hF (y.1.1.1.obj firstPoint)
  have := hF (e.edge.1.1.1.obj span)
  have := hF (e.edge.1.1.1.obj (point 1))
  have : Quasicategory (CatInfty.obj (Γ.app _ x)).obj := (CatInfty.obj (Γ.app _ x)).property
  have := isIso_toFinPtd_map e he firstPoint_le_span
  have := isIso_toFinPtd_map e he point_one_le_span
  have hf : ux ≫ f = u := hom_units_ext hone
    (by rw [Functor.map_comp, Functor.map_comp]; infer_instance) hu
  have hb : uy₁ ≫ b = u := hom_units_ext hone
    (by rw [Functor.map_comp, Functor.map_comp]; infer_instance) hu
  let d := (F.map f).app _ ((F.map ux).app _ v)
  have hd : d = (F.map u).app _ v := by
    rw [← hf, F.map_comp]
    rfl
  let α : Edge ((F.map b).app _ (G.app _ d)) d :=
    (MapEdge.component ε h₀ h₁ d).ofEq rfl rfl
  have hα : IsHomUniversal (F.map b) α := IsTerminalArrow.isHomUniversal hex α (hε d)
  have huy₁ : IsEquivalence (F.map uy₁) := by
    rw [F.map_comp]
    exact huy'.comp (isEquivalence_of_isIso _)
  have hG := vertexIso_app_of_representableBy huy₁ hα (w := w) (by
    rw [hd, ← F.map_comp, hb]
    exact hw)
  obtain ⟨j₁⟩ := vertexIso_app_of_areNaturallyEquivalent (hval e h₀ h₁ hε) z
  obtain ⟨j₂⟩ := hz
  obtain ⟨j₃⟩ := hG
  let K := hoFunctor.map (F.map (eqToHom (tgt_point e)))
  refine ⟨j₁ ≪≫ (hoFunctor.map (F.map f ≫ G ≫ F.map (eqToHom (tgt_point e)))).toFunctor.mapIso j₂
    ≪≫ K.toFunctor.mapIso j₃ ≪≫ eqToIso (congrArg hoObj ?_)⟩
  change (F.map uy₁ ≫ F.map (eqToHom (tgt_point e))).app _ w = _
  rw [← F.map_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end spanDiagramsOver

/-- An object is the value of a right adjoint of an equivalence at its image. -/
theorem nonempty_representableBy_app {A B : SSet.{u}} {f : A ⟶ B} (hf : IsEquivalence f)
    (v : A _⦋0⦌) :
    Nonempty (((hoFunctor.map f).toFunctor.op ⋙ yoneda.obj (hoObj (f.app _ v))).RepresentableBy
      (hoObj v)) := by
  have := isEquivalence_hoFunctor_map hf
  exact ⟨{ homEquiv := fun {X} => (Functor.FullyFaithful.ofFullyFaithful
              (hoFunctor.map f).toFunctor).homEquiv (X := X) (Y := hoObj v)
           homEquiv_comp := fun a b => (hoFunctor.map f).toFunctor.map_comp a b }⟩

namespace spanDiagramsOver

open PointedTuple SpanShape

variable {C : Type (u + 1)} [Category.{u} C] {one : C} (hone : IsTerminal one)
  {F : PointedTuple C ⥤ SSet.{u}}

/-- A vertex of correspondences is given by its tuple. -/
theorem vertex_ext {a b : (spanDiagramsOver F toFinPtd) _⦋0⦌}
    (h : a.1.1.1.obj firstPoint = b.1.1.1.obj firstPoint) : a = b := by
  have hpt : ∀ z : SpanShape.{u} 0, z = firstPoint := fun z =>
    SpanShape.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _)
  refine Subtype.ext (Prod.ext (Subtype.ext (CategoryTheory.Functor.ext
    (fun z => by rw [hpt z]; exact h) fun z z' g => ?_)) (ComposableArrows.ext₀ ?_))
  · obtain rfl := hpt z
    obtain rfl := hpt z'
    rw [show g = 𝟙 _ from Subsingleton.elim _ _, a.1.1.1.map_id, b.1.1.1.map_id]
    simp
  · exact (Functor.congr_obj a.2 firstPoint).symm.trans
      ((congrArg toFinPtd.obj h).trans (Functor.congr_obj b.2 firstPoint))

/-- The pointed set of a tuple in a correspondence is the one at the last end. -/
theorem index_obj_eq {n : SimplexCategoryᵒᵖ} (c : (spanDiagramsOver F toFinPtd).obj n)
    {a : ComposableArrows FinPtd.{u + 1} n.unop.len} (h : c.1.2 = a)
    (z : SpanShape.{u} n.unop.len) :
    (c.1.1.1.obj z).index = a.obj z.last :=
  (Functor.congr_obj c.2 z).trans (congrArg (fun a' => a'.obj z.last) h)

/-- The units on one position, read in the fibre over `⟨1⟩`. -/
theorem units_mem_underlying
    (hunits : ∀ (n : ℕ) (a : ComposableArrows FinPtd.{u + 1} n),
      SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ a ⋙ PointedTuple.units hone))
    {M : SSet.{u + 1}} {q : M ⟶ NFin.{u + 1}} {T : spanDiagramsOver F toFinPtd ⟶ M}
    (hT : T ≫ q = (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1})) :
    T.app _ ((units hone hunits).app _ (NFin.pt 1)) ∈ (underlying q).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff q _ _).2 (ConcreteCategory.congr_hom (congr_app hT _)
    ((units hone hunits).app _ (NFin.pt 1)))

/-- A map over pointed finite sets keeps the chain of a correspondence. -/
theorem app_eq_chain {M : SSet.{u + 1}} {q : M ⟶ NFin.{u + 1}}
    {T : spanDiagramsOver F toFinPtd ⟶ M}
    (hT : T ≫ q = (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}))
    {n : SimplexCategoryᵒᵖ} (c : (spanDiagramsOver F toFinPtd).obj n) :
    q.app n (T.app n c) = c.1.2 :=
  ConcreteCategory.congr_hom (congr_app hT n) c

variable (hF : ∀ X, Quasicategory (F.obj X))
  (hfwd : ∀ (n : ℕ) (G : Fin (n + 1) ⥤ PointedTuple C),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ G))
  (hright : ∀ {X Y : PointedTuple C} (b : X ⟶ Y), IsIso (toFinPtd.map b) →
    HasTerminalArrows (F.map b) →
    ∃ (G : F.obj Y ⟶ F.obj X) (ε : F.obj Y ⊗ Δ[1] ⟶ F.obj Y), ι₀ ≫ ε = G ≫ F.map b ∧
      ι₁ ≫ ε = 𝟙 _ ∧ ∀ d, IsTerminalArrow (F.map b) (G.app _ d) (homotopyTrace ε d))
  {M : SSet.{u + 1}} {q : M ⟶ NFin.{u + 1}} {Γ' : M ⟶ CatInfty.{u}}
  {T : spanDiagramsOver F toFinPtd ⟶ M}
  (ν : ∀ x, (CatInfty.obj ((T ≫ Γ').app _ x)).obj ⟶ F.obj (x.1.1.1.obj firstPoint))
  (hν : ∀ x, IsEquivalence (ν x))
  (hval : ∀ {x y : (spanDiagramsOver F toFinPtd) _⦋0⦌} (e : Edge x y)
    {G : F.obj (e.edge.1.1.1.obj span) ⟶ F.obj (e.edge.1.1.1.obj (point 1))}
    {ε : F.obj (e.edge.1.1.1.obj span) ⊗ Δ[1] ⟶ F.obj (e.edge.1.1.1.obj span)},
    ι₀ ≫ ε = G ≫ F.map (e.edge.1.1.1.map (homOfLE point_one_le_span)) → ι₁ ≫ ε = 𝟙 _ →
    (∀ d, IsTerminalArrow (F.map (e.edge.1.1.1.map (homOfLE point_one_le_span)))
      (G.app _ d) (homotopyTrace ε d)) →
    AreNaturallyEquivalent ((CatInfty.functor (e.map (T ≫ Γ'))).hom ≫ ν y)
      (ν x ≫ F.map (eqToHom (src_firstPoint e) ≫
        e.edge.1.1.1.map (homOfLE firstPoint_le_span)) ≫ G ≫ F.map (eqToHom (tgt_point e))))

include hF hfwd hν hval in
/-- A forward correspondence along a map that goes to an equivalence acts by an equivalence. -/
theorem exists_forwardEdge {x y : (spanDiagramsOver F toFinPtd) _⦋0⦌}
    (f : x.1.1.1.obj firstPoint ⟶ y.1.1.1.obj firstPoint) (hf : IsEquivalence (F.map f))
    (hx : (x.1.1.1.obj firstPoint).index = FinPtd.of.{u + 1} 1)
    (hy : (y.1.1.1.obj firstPoint).index = FinPtd.of.{u + 1} 1)
    (hfi : IsIso (toFinPtd.map f)) :
    ∃ e : Edge x y, e.edge.1.2 = NFin.{u + 1}.σ 0 (NFin.pt 1) ∧
      IsEquivalence (CatInfty.functor (e.map (T ≫ Γ'))).hom ∧
        IsIso (e.edge.1.1.1.map (homOfLE point_one_le_span)) := by
  let c := ComposableArrows.mk₁ f
  let e₀ : (spanDiagramsOver F toFinPtd) _⦋1⦌ :=
    ⟨(⟨lastFunctor 1 ⋙ c, hfwd 1 c⟩, c ⋙ toFinPtd), rfl⟩
  let e : Edge x y := Edge.mk e₀ (vertex_ext rfl) (vertex_ext rfl)
  have hb : IsIso (e.edge.1.1.1.map (homOfLE point_one_le_span)) := by
    change IsIso (c.map (𝟙 (1 : Fin 2)))
    rw [c.map_id]
    infer_instance
  refine ⟨e, ComposableArrows.ext₁ hx hy ?_, ?_, hb⟩
  · refine (FinPtd.eq_eqToHom_of_isIso hx hy (toFinPtd.map f) hfi).trans ?_
    have hmid : IsIso ((NFin.{u + 1}.σ 0 (NFin.pt 1) : NFin.{u + 1} _⦋1⦌) :
        ComposableArrows FinPtd.{u + 1} 1).hom :=
      Functor.map_isIso (show ComposableArrows FinPtd.{u + 1} 0 from NFin.pt.{u + 1} 1)
        (𝟙 (0 : Fin 1))
    exact (FinPtd.eq_eqToHom_of_isIso hx hy _
      ((eqToIso hx ≪≫ @asIso _ _ _ _ _ hmid ≪≫ eqToIso hy.symm).isIso_hom)).symm
  · let b := e.edge.1.1.1.map (homOfLE point_one_le_span)
    have : IsIso b := hb
    have := hF (e.edge.1.1.1.obj span)
    have := hF (e.edge.1.1.1.obj (point 1))
    have := hF (x.1.1.1.obj firstPoint)
    have := hF (y.1.1.1.obj firstPoint)
    have hex := e.edge.1.1.2.terminal point_one_le_span (x := point 1) rfl
    have hv := hval e (G := F.map (inv b)) (ε := fst _ _)
      ((lift_fst _ _).trans ((F.map_id _).symm.trans
        ((congrArg F.map (IsIso.inv_hom_id b).symm).trans (F.map_comp _ _))))
      (lift_fst _ _) (fun d => by
        have h := InfinityCat.isTerminalArrow_of_isIso (F.map b) hex d
        rw [← Functor.map_inv] at h
        refine (congrArg (IsTerminalArrow _ _) ?_).mp h
        exact ((congrArg (homotopyTrace · d) (Category.comp_id (fst _ Δ[1]))).symm.trans
          (homotopyTrace_fst (𝟙 _) d)).symm)
    refine IsEquivalence.of_comp_right (hν y) (IsEquivalence.of_areNaturallyEquivalent ?_ hv.symm)
    refine (hν x).comp (IsEquivalence.comp ?_ ((isEquivalence_of_isIso _).comp
      (isEquivalence_of_isIso _)))
    exact cast (congrArg (fun g => IsEquivalence (F.map g)) (Category.id_comp f).symm) hf

variable {X : SSet.{u + 1}} {π : X ⟶ NFin.{u + 1}}
  (corr : nerve X.Elements ⟶ spanDiagramsOver F toFinPtd)
  (hcorr : corr ≫ (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}) =
    firstVertex X ≫ π)
  {H : X ⟶ M} {η : nerve X.Elements ⊗ Δ[1] ⟶ M}
  (η₀ : ι₀ ≫ η = firstVertex X ≫ H) (η₁ : ι₁ ≫ η = corr ≫ T)
  (hη : IsInvertibleTransformation η)
  (hΨ : ∀ f, FixesFirst X f → M.IsInvertibleEdge ((corr ≫ T).app _ f))

include hcorr in
/-- The correspondences lie over the first vertices. -/
theorem chain_eq_firstVertex {n : SimplexCategoryᵒᵖ} (g : (nerve X.Elements).obj n) :
    (corr.app n g).1.2 = π.app n ((firstVertex X).app n g) := by
  have h := ConcreteCategory.congr_hom (congr_app hcorr n) g
  exact h

include hone hF hright hν hval hcorr hη hΨ in
/-- **A descended map along an edge over `⟨1⟩`** whose middle at the source is like the units:
the image of an object of the units goes to that of a value of the right adjoint. -/
theorem vertexIso_descendedEdge [Quasicategory M] {x y : X _⦋0⦌} (f : Edge x y)
    (hf : π.app _ f.edge = NFin.{u + 1}.σ 0 (NFin.pt 1))
    {ux : unitsObj one (FinPtd.of.{u + 1} 1) ⟶
      (corr.app _ (Pair.vertexElement x)).1.1.1.obj firstPoint}
    (hux : IsIso (toFinPtd.map ux)) (hux' : IsEquivalence (F.map ux))
    {uy : unitsObj one (FinPtd.of.{u + 1} 1) ⟶
      (corr.app _ (Pair.vertexElement y)).1.1.1.obj firstPoint}
    (huy : IsIso (toFinPtd.map uy)) (huy' : IsEquivalence (F.map uy))
    (hsrc : ∀ u : unitsObj one (FinPtd.of.{u + 1} 1) ⟶
        (corr.app _ (nerve.edgeMk (toSource f)).edge).1.1.1.obj span,
      IsIso (toFinPtd.map u) → IsEquivalence (F.map u))
    {u : unitsObj one (FinPtd.of.{u + 1} 1) ⟶
      (corr.app _ (nerve.edgeMk (toTarget f)).edge).1.1.1.obj span}
    (hu : IsIso (toFinPtd.map u)) {v w : (F.obj (unitsObj one (FinPtd.of.{u + 1} 1))) _⦋0⦌}
    (hw : Nonempty (((hoFunctor.map (F.map u)).toFunctor.op ⋙
      yoneda.obj (hoObj ((F.map u).app _ v))).RepresentableBy (hoObj w)))
    {z : (CatInfty.obj (Γ'.app _ (H.app _ x))).obj _⦋0⦌}
    (hz : (F.obj _).VertexIso
      ((ν _).app _ ((CatInfty.functor ((SpanDescent.vertexArrow η η₀ η₁ x).map Γ')).hom.app _ z))
      ((F.map ux).app _ v)) :
    (F.obj _).VertexIso
      ((ν _).app _ ((CatInfty.functor ((SpanDescent.vertexArrow η η₀ η₁ y).map Γ')).hom.app _
        ((CatInfty.functor ((f.map H).map Γ')).hom.app _ z))) ((F.map uy).app _ w) := by
  obtain ⟨wf, d, d', -, hd₁, hd₂, hd₃, hd₄⟩ :=
    (exists_edges_of_transformation η η₀ η₁ hη).2 f
  have e₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 hd₁
  have e₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 hd₂
  have e₃ := (TwoCells.nonempty_compStruct_iff _ _ _).1 hd₃
  have e₄ := (TwoCells.nonempty_compStruct_iff _ _ _).1 hd₄
  have e₁' := e₁.trans (e₂.symm.trans ((congrArg (· ≫ _)
    (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)))
  have hedge : ∀ (g : (nerve X.Elements) _⦋1⦌),
      π.app _ ((firstVertex X).app _ g) = NFin.{u + 1}.σ 0 (NFin.pt 1) →
      (corr.app _ g).1.2 = NFin.{u + 1}.σ 0 (NFin.pt 1) := fun g hg =>
    (chain_eq_firstVertex corr hcorr g).trans hg
  have hπx : π.app _ x = NFin.pt 1 := by
    rw [← f.src_eq, δ_naturality_apply, hf]
    exact δ_comp_σ_succ_apply (i := (0 : Fin 1)) _
  have hes := hedge _ ((congrArg (π.app _) (firstVertex_toSource f)).trans
    ((σ_naturality_apply π 0 x).trans (congrArg (NFin.{u + 1}.σ 0) hπx)))
  have het := hedge _ ((congrArg (π.app _) (firstVertex_toTarget f)).trans hf)
  let z₁ : (nerve X.Elements) _⦋0⦌ := ComposableArrows.mk₀ (X.elementsMk (op ⦋1⦌) f.edge)
  obtain ⟨uf, huf⟩ := exists_hom_units hone (P := (corr.app _ z₁).1.1.1.obj firstPoint) (by
    exact index_obj_eq _ ((chain_eq_firstVertex corr hcorr z₁).trans
      ((congrArg (π.app _) (firstVertex_edge f)).trans hπx)) firstPoint)
  obtain ⟨-, -, g, -, hg⟩ := hν (corr.app _ z₁)
  have hz₂ := vertexIso_app_of_areNaturallyEquivalent hg ((F.map uf).app _ v)
  let fs := (nerve.edgeMk (toSource f)).map corr
  let ft := (nerve.edgeMk (toTarget f)).map corr
  obtain ⟨us, hus⟩ := exists_hom_units hone (P := fs.edge.1.1.1.obj span)
    ((Functor.congr_obj fs.edge.2 span).trans (congrArg (fun a => a.obj 1) hes))
  obtain ⟨k₃⟩ := vertexIso_edge hone hF hright ν hval fs hes huf hux hux' hus
    (nonempty_representableBy_app (hsrc us hus) v) hz₂
  obtain ⟨k₁⟩ := CatTransfer.vertexIso_of_homMk_eq Γ' e₁' z
  obtain ⟨k₂⟩ := hz
  have hsinv : IsEquivalence (CatInfty.functor
      (((nerve.edgeMk (toSource f)).map (corr ≫ T)).map Γ')).hom :=
    CatTransfer.isEquivalence_functor (((isInvertibleEdge_iff_edge _).2
      (hΨ _ (rfl : FixesFirst X (nerve.edgeMk (toSource f)).edge))).map Γ')
  obtain ⟨k₅⟩ := hsinv.vertexIso_of_map ((hν _).vertexIso_of_map
    ⟨(hoFunctor.map (ν _)).toFunctor.mapIso k₁.symm ≪≫ k₂ ≪≫ k₃.symm⟩)
  obtain ⟨k₄⟩ := vertexIso_edge hone hF hright ν hval ft het huf huy huy' hu hw hz₂
  obtain ⟨k₆⟩ := CatTransfer.vertexIso_of_homMk_eq Γ' e₃ z
  obtain ⟨k₇⟩ := CatTransfer.vertexIso_of_homMk_eq Γ' e₄ z
  exact ⟨(hoFunctor.map (ν _)).toFunctor.mapIso (k₇.symm ≪≫ k₆ ≪≫
    (hoFunctor.map (CatInfty.functor
      (((nerve.edgeMk (toTarget f)).map (corr ≫ T)).map Γ')).hom).toFunctor.mapIso k₅) ≪≫ k₄⟩

variable (hunits : ∀ (n : ℕ) (a : ComposableArrows FinPtd.{u + 1} n),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ a ⋙ PointedTuple.units hone))
  (hT : T ≫ q = (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}))
  (hcons : ∀ {a b : (spanDiagramsOver F toFinPtd) _⦋0⦌} (e : Edge a b),
    e.edge.1.2 = NFin.{u + 1}.σ 0 (NFin.pt 1) →
      IsEquivalence (CatInfty.functor (e.map (T ≫ Γ'))).hom → M.IsInvertibleEdge (T.app _ e.edge))
  (hH : H ≫ q = π) (hηq : η ≫ q = fst _ _ ≫ firstVertex X ≫ π)

include hF hfwd hright hν hval hcorr η₀ η₁ hη hΨ hcons hH hηq in
/-- **The value of a descended map at an edge with units at both ends**, conjugated so that the
edge `ε₀` between the same ends gives the identity: it carries an object of the units that is `v`
to one that is a value of the right adjoint of pulling back at the middle. -/
theorem exists_conjugate_pushPull [InnerFibration q]
    {m x' y' : (underlying q : SSet.{u + 1}) _⦋0⦌} {e : Edge m m} {a a₀ : Edge x' y'}
    {l : Edge x' m} {r : Edge y' m} (hl : (underlying q : SSet.{u + 1}).IsInvertibleEdge l.edge)
    (hae : homMk a.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated ≫ homMk e.toTruncated)
    (ha₀r : homMk a₀.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated)
    {x y : X _⦋0⦌} (ε ε₀ : Edge x y) (ha : a.edge.1 = H.app _ ε.edge)
    (ha₀ : a₀.edge.1 = H.app _ ε₀.edge)
    (hsx : ∀ u : unitsObj one (FinPtd.of.{u + 1} 1) ⟶
        (corr.app _ (Pair.vertexElement x)).1.1.1.obj firstPoint,
      IsIso (toFinPtd.map u) → IsEquivalence (F.map u))
    (hsy : ∀ u : unitsObj one (FinPtd.of.{u + 1} 1) ⟶
        (corr.app _ (Pair.vertexElement y)).1.1.1.obj firstPoint,
      IsIso (toFinPtd.map u) → IsEquivalence (F.map u))
    (hsrc : ∀ u : unitsObj one (FinPtd.of.{u + 1} 1) ⟶
        (corr.app _ (nerve.edgeMk (toSource ε)).edge).1.1.1.obj span,
      IsIso (toFinPtd.map u) → IsEquivalence (F.map u))
    (hsrc₀ : ∀ u : unitsObj one (FinPtd.of.{u + 1} 1) ⟶
        (corr.app _ (nerve.edgeMk (toSource ε₀)).edge).1.1.1.obj span,
      IsIso (toFinPtd.map u) → IsEquivalence (F.map u))
    (htgt₀ : ∀ u : unitsObj one (FinPtd.of.{u + 1} 1) ⟶
        (corr.app _ (nerve.edgeMk (toTarget ε₀)).edge).1.1.1.obj span,
      IsIso (toFinPtd.map u) → IsEquivalence (F.map u))
    {u : unitsObj one (FinPtd.of.{u + 1} 1) ⟶
      (corr.app _ (nerve.edgeMk (toTarget ε)).edge).1.1.1.obj span}
    (hu : IsIso (toFinPtd.map u)) {v w : (F.obj (unitsObj one (FinPtd.of.{u + 1} 1))) _⦋0⦌}
    (hw : Nonempty (((hoFunctor.map (F.map u)).toFunctor.op ⋙
      yoneda.obj (hoObj ((F.map u).app _ v))).RepresentableBy (hoObj w)))
    {z₀ y₀ : (CatInfty.obj ((T ≫ Γ').app _ ((units hone hunits).app _ (NFin.pt 1)))).obj _⦋0⦌}
    (hz₀ : (F.obj (unitsObj one (FinPtd.of.{u + 1} 1))).VertexIso ((ν _).app _ z₀) v)
    (hy₀ : (F.obj (unitsObj one (FinPtd.of.{u + 1} 1))).VertexIso ((ν _).app _ y₀) w) :
    ∃ i : Edge (X := (underlying q : SSet.{u + 1}))
        ⟨_, units_mem_underlying hone hunits hT⟩ m,
      IsInvertibleEdge i ∧
        (CatInfty.obj (((underlying q).ι ≫ Γ').app _ m)).obj.VertexIso
          ((CatInfty.functor (e.map ((underlying q).ι ≫ Γ'))).hom.app _
            ((CatInfty.functor (i.map ((underlying q).ι ≫ Γ'))).hom.app _ z₀))
          ((CatInfty.functor (i.map ((underlying q).ι ≫ Γ'))).hom.app _ y₀) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory M := quasicategory_of_innerFibration q
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  have hqpt : ∀ z : (underlying q : SSet.{u + 1}) _⦋0⦌, q.app _ z.1 = NFin.pt 1 := fun z =>
    (vertex_mem_fibre_iff q _ _).1 z.2
  have hq₁ : ∀ {a b : (underlying q : SSet.{u + 1}) _⦋0⦌} (g : Edge a b),
      q.app _ g.edge.1 = NFin.{u + 1}.σ 0 (NFin.pt 1) := fun g =>
    (ConcreteCategory.congr_hom (congr_app (fibre_ι_comp q (NFin.pt 1)) _) g.edge).trans
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => NFin.{u + 1}.map φ.op (NFin.pt 1)) (Subsingleton.elim _ _))
  have hx₁ : x'.1 = H.app _ x := by
    rw [← ε.src_eq, ← a.src_eq, δ_naturality_apply, ← ha]
    rfl
  have hy₁ : y'.1 = H.app _ y := by
    rw [← ε.tgt_eq, ← a.tgt_eq, δ_naturality_apply, ← ha]
    rfl
  have hπε : π.app _ ε.edge = NFin.{u + 1}.σ 0 (NFin.pt 1) := by
    rw [← hH, NatTrans.comp_app_apply, ← ha, hq₁]
  have hπε₀ : π.app _ ε₀.edge = NFin.{u + 1}.σ 0 (NFin.pt 1) := by
    rw [← hH, NatTrans.comp_app_apply, ← ha₀, hq₁]
  have hπx : π.app _ x = NFin.pt 1 := by
    rw [← hH, NatTrans.comp_app_apply, ← hx₁, hqpt]
  have hπy : π.app _ y = NFin.pt 1 := by
    rw [← hH, NatTrans.comp_app_apply, ← hy₁, hqpt]
  have hidx : ∀ z : X _⦋0⦌, π.app _ z = NFin.pt 1 →
      ((corr.app _ (Pair.vertexElement z)).1.1.1.obj firstPoint).index = FinPtd.of.{u + 1} 1 :=
    fun z hz => index_obj_eq _ ((chain_eq_firstVertex corr hcorr _).trans
      ((congrArg (π.app _) (Pair.firstVertex_vertexElement z)).trans hz)) firstPoint
  obtain ⟨ux, hux⟩ := exists_hom_units hone (hidx x hπx)
  obtain ⟨uy, huy⟩ := exists_hom_units hone (hidx y hπy)
  obtain ⟨ut, hut⟩ := exists_hom_units hone
    (P := (corr.app _ (nerve.edgeMk (toTarget ε₀)).edge).1.1.1.obj span) (by
      exact index_obj_eq _ ((chain_eq_firstVertex corr hcorr _).trans
        ((congrArg (π.app _) (firstVertex_toTarget ε₀)).trans hπε₀)) span)
  let vx := SpanDescent.vertexArrow η η₀ η₁ x
  let vy := SpanDescent.vertexArrow η η₀ η₁ y
  have hc := (exists_edges_of_transformation η η₀ η₁ hη).1
  -- the two edges, read at their ends
  have key : ∀ (x₁ y₁ : M _⦋0⦌) (A A₀ : Edge x₁ y₁)
      (B : Edge x₁ ((corr ≫ T).app _ (Pair.vertexElement x))),
      x₁ = H.app _ x → y₁ = H.app _ y → A.edge = H.app _ ε.edge → A₀.edge = H.app _ ε₀.edge →
      B.edge = vx.edge → ∀ p p',
        (F.obj _).VertexIso ((ν _).app _ ((CatInfty.functor (B.map Γ')).hom.app _ p))
          ((F.map ux).app _ v) →
        (F.obj _).VertexIso ((ν _).app _ ((CatInfty.functor (B.map Γ')).hom.app _ p'))
          ((F.map ux).app _ w) →
        (CatInfty.obj (Γ'.app _ y₁)).obj.VertexIso ((CatInfty.functor (A.map Γ')).hom.app _ p)
          ((CatInfty.functor (A₀.map Γ')).hom.app _ p') := by
    rintro x₁ y₁ A A₀ B rfl rfl hA hA₀ hB p p' hp hp'
    obtain rfl : A = ε.map H := Edge.ext hA
    obtain rfl : A₀ = ε₀.map H := Edge.ext hA₀
    obtain rfl : B = vx := Edge.ext hB
    obtain ⟨k₁⟩ := vertexIso_descendedEdge hone hF hright ν hν hval corr hcorr η₀ η₁ hη hΨ ε hπε
      hux (hsx ux hux) huy (hsy uy huy) hsrc hu hw hp
    obtain ⟨k₂⟩ := vertexIso_descendedEdge hone hF hright ν hν hval corr hcorr η₀ η₁ hη hΨ ε₀ hπε₀
      hux (hsx ux hux) huy (hsy uy huy) hsrc₀ hut
      (nonempty_representableBy_app (htgt₀ ut hut) w) hp'
    exact (CatTransfer.isEquivalence_functor ((hc y).map Γ')).vertexIso_of_map
      ((hν _).vertexIso_of_map ⟨k₁ ≪≫ k₂.symm⟩)
  -- the edge from the units
  obtain ⟨j, hj, hjeq, hjb⟩ := exists_forwardEdge hF hfwd ν hν hval
    (x := (units hone hunits).app _ (NFin.pt 1)) (y := corr.app _ (Pair.vertexElement x))
    ux (hsx ux hux) rfl (hidx x hπx) hux
  let r₀ : (underlying q : SSet.{u + 1}) _⦋0⦌ := ⟨_, units_mem_underlying hone hunits hT⟩
  have hmem : (corr ≫ T).app _ (Pair.vertexElement x) ∈ (underlying q).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff q _ _).2 (((app_eq_chain hT _).trans
      (chain_eq_firstVertex corr hcorr _)).trans
        ((congrArg (π.app _) (Pair.firstVertex_vertexElement x)).trans hπx))
  let Ψx : (underlying q : SSet.{u + 1}) _⦋0⦌ := ⟨_, hmem⟩
  have hjq : q.app _ (T.app _ j.edge) = NFin.{u + 1}.σ 0 (NFin.pt 1) :=
    (app_eq_chain hT j.edge).trans hj
  let jf : Edge r₀ Ψx := Edge.mk ⟨T.app _ j.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hjq⟩
    (Subtype.ext (j.map T).src_eq) (Subtype.ext (j.map T).tgt_eq)
  have hvxq : q.app _ vx.edge = NFin.{u + 1}.σ 0 (NFin.pt 1) := by
    refine (SSet.yonedaEquiv_comp _ q).symm.trans ?_
    rw [Category.assoc, hηq]
    refine (component_fst_comp (firstVertex X ≫ π) (Pair.vertexElement x)).trans ?_
    exact congrArg (NFin.{u + 1}.σ 0)
      ((congrArg (π.app _) (Pair.firstVertex_vertexElement x)).trans hπx)
  let vf : Edge x' Ψx := Edge.mk ⟨vx.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hvxq⟩
    (Subtype.ext (vx.src_eq.trans hx₁.symm)) (Subtype.ext vx.tgt_eq)
  have hvf : IsInvertibleEdge vf := by
    obtain ⟨e', he', hi'⟩ := exists_invertible_fibre_edge (hc x) hvxq
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e') (Subtype.ext he') hi'
  have hjf : IsInvertibleEdge jf := by
    obtain ⟨e', he', hi'⟩ := exists_invertible_fibre_edge (f := j.map T)
      ((isInvertibleEdge_iff_edge _).2 (hcons j hj hjeq)) hjq
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e') (Subtype.ext he') hi'
  have := (SSet.isInvertibleEdge_iff_isIso_homMk vf).1 ((isInvertibleEdge_iff_edge _).1 hvf)
  have := (SSet.isInvertibleEdge_iff_isIso_homMk jf).1 ((isInvertibleEdge_iff_edge _).1 hjf)
  have := (SSet.isInvertibleEdge_iff_isIso_homMk l).1 hl
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (underlying q : SSet.{u + 1})) jf.toTruncated ≫
      inv (homMk (V := (truncation 2).obj (underlying q : SSet.{u + 1})) vf.toTruncated))
  have hkv : homMk (V := (truncation 2).obj (underlying q : SSet.{u + 1})) k.toTruncated ≫
      homMk (V := (truncation 2).obj (underlying q : SSet.{u + 1})) vf.toTruncated =
      homMk (V := (truncation 2).obj (underlying q : SSet.{u + 1})) jf.toTruncated := by
    rw [hk, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (underlying q : SSet.{u + 1})) k.toTruncated ≫
    homMk (V := (truncation 2).obj (underlying q : SSet.{u + 1})) l.toTruncated)
  refine ⟨i, (isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk i).2
    (by rw [hi, hk]; infer_instance)), ?_⟩
  let G := (underlying q).ι ≫ Γ'
  let fn := fun {b b' : (underlying q : SSet.{u + 1}) _⦋0⦌} (g : Edge b b')
      (p : (CatInfty.obj (G.app _ b)).obj _⦋0⦌) => (CatInfty.functor (g.map G)).hom.app _ p
  -- `v` and `w` at the source of the edge
  have marks : ∀ {p₀ : (CatInfty.obj (G.app _ r₀)).obj _⦋0⦌}
      {v' : (F.obj (unitsObj one (FinPtd.of.{u + 1} 1))) _⦋0⦌},
      (F.obj (unitsObj one (FinPtd.of.{u + 1} 1))).VertexIso ((ν _).app _ p₀) v' →
      (F.obj _).VertexIso ((ν _).app _ (fn vf (fn k p₀))) ((F.map ux).app _ v') := by
    intro p₀ v' hp
    obtain ⟨us, hus⟩ := exists_hom_units hone (P := j.edge.1.1.1.obj span)
      ((Functor.congr_obj j.edge.2 span).trans (congrArg (fun a => a.obj 1) hj))
    obtain ⟨k₁⟩ := CatTransfer.vertexIso_of_homMk_eq G hkv p₀
    have hus' : IsEquivalence (F.map us) := by
      have hc' : (ux ≫ eqToHom (tgt_point j).symm) ≫
          j.edge.1.1.1.map (homOfLE point_one_le_span) = us := by
        have := isIso_toFinPtd_map j hj point_one_le_span
        exact hom_units_ext hone (by rw [Functor.map_comp, Functor.map_comp]; infer_instance) hus
      rw [← hc', F.map_comp, F.map_comp]
      refine ((hsx ux hux).comp ?_).comp ?_
      · have := hF (j.edge.1.1.1.obj (point 1))
        have := hF ((corr.app _ (Pair.vertexElement x)).1.1.1.obj firstPoint)
        exact isEquivalence_of_isIso _
      · have := hF (j.edge.1.1.1.obj span)
        have := hF (j.edge.1.1.1.obj (point 1))
        exact isEquivalence_of_isIso _
    obtain ⟨k₂⟩ := vertexIso_edge hone hF hright ν hval j hj (ux := 𝟙 _)
      (by exact Functor.map_isIso toFinPtd (𝟙 _)) hux (hsx ux hux) hus
      (nonempty_representableBy_app hus' v') (z := p₀)
      (by erw [F.map_id]; exact hp)
    exact ⟨(hoFunctor.map (ν _)).toFunctor.mapIso k₁.symm ≪≫ k₂⟩
  obtain ⟨k₁⟩ := key x'.1 y'.1 (a.map (underlying q).ι) (a₀.map (underlying q).ι)
    (vf.map (underlying q).ι) hx₁ hy₁ ha ha₀ rfl _ _ (marks hz₀) (marks hy₀)
  obtain ⟨k₂⟩ := CatTransfer.vertexIso_of_homMk_eq G hi.symm z₀
  obtain ⟨k₃⟩ := CatTransfer.vertexIso_of_homMk_eq G hi.symm y₀
  obtain ⟨c, hc'⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (underlying q : SSet.{u + 1})) l.toTruncated ≫
    homMk (V := (truncation 2).obj (underlying q : SSet.{u + 1})) e.toTruncated)
  obtain ⟨k₄⟩ := CatTransfer.vertexIso_of_homMk_eq G hc'.symm (fn k z₀)
  obtain ⟨k₅⟩ := CatTransfer.vertexIso_of_homMk_eq G (hae.trans hc'.symm) (fn k z₀)
  obtain ⟨k₆⟩ := CatTransfer.vertexIso_of_homMk_eq G ha₀r (fn k y₀)
  let R := hoFunctor.map (CatInfty.functor (r.map G)).hom
  let E := hoFunctor.map (CatInfty.functor (e.map G)).hom
  exact ⟨E.toFunctor.mapIso k₂ ≪≫ k₄.symm ≪≫ k₅ ≪≫ R.toFunctor.mapIso k₁ ≪≫ k₆.symm ≪≫
    k₃.symm⟩

end spanDiagramsOver

end InfinityCat
