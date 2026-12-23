import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine
import Canon.Lemmas.InfinityCat.ArrowCollapse
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.OrthogonalSpectrum.Const
import Canon.Lemmas.OrthogonalSpectrum.SignModel
import Canon.Lemmas.OrthogonalSpectrum.TrivialFixedPoints
import Canon.Lemmas.SSet.FunctorComplexHo
import Canon.Lemmas.Topology.WeakHomotopyEquivContractible

/-!
# Tests for natural equivalence of maps and localizations of nerves

`SSet.NatEquiv F F'` says that the maps `F, F' : C ⟶ D` are isomorphic as objects of the
homotopy category of `Fun(C, D)`. It is an equivalence relation, stable under composition on
either side; naturally equivalent maps have isomorphic values at every vertex; constant maps
are naturally equivalent when their values are isomorphic, and between nerves of categories
naturally isomorphic functors give naturally equivalent maps. Between nerves of partially
ordered sets the relation is equality, so the two vertices of the nerve of `0 < 1` are not
naturally equivalent.

A `SSet.NerveLocalization C W` is a quasicategory with a map from the nerve of `C` that
inverts `W` and is universal for this. The tests derive the universal property on objects: a
map from the nerve to a quasicategory factors through the localization, up to natural
equivalence, exactly when it inverts `W`, and two maps out of the localization are naturally
equivalent exactly when they are so on the nerve. Hence two localizations at `W` are
equivalent under the nerve. The identity of the nerve is a localization exactly when `W`
consists of isomorphisms; the vertex `0` of the nerve of `0 < 1` is not a localization of
the category with one object and one morphism. The map of the nerve of `0 < 1` to the point is
a localization at the arrow `0 ⟶ 1`, which it collapses, and none at the empty class: a
localization need not be an equivalence, and it is one only for a class that is already
inverted.
-/

namespace SSet

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

universe v u

variable {C C' D D' : SSet.{u}}

/-! ### Natural equivalence of maps -/

/-- Two maps are naturally equivalent exactly when the vertices that they name in `Fun(C, D)`
are isomorphic in its homotopy category. -/
theorem natEquiv_iff_vertexIso (F F' : C ⟶ D) :
    NatEquiv F F' ↔ ((ihom C).obj D).VertexIso (diagramVertex F) (diagramVertex F') :=
  Iff.rfl

/-- Every map is naturally equivalent to itself. -/
theorem natEquiv_refl (F : C ⟶ D) : NatEquiv F F :=
  ⟨Iso.refl _⟩

/-- Natural equivalence is symmetric. -/
theorem NatEquiv.symm {F F' : C ⟶ D} (h : NatEquiv F F') : NatEquiv F' F := by
  obtain ⟨e⟩ := h
  exact ⟨e.symm⟩

/-- Natural equivalence is transitive. -/
theorem NatEquiv.trans {F F' F'' : C ⟶ D} (h : NatEquiv F F') (h' : NatEquiv F' F'') :
    NatEquiv F F'' := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨e ≪≫ e'⟩

/-- Composing two naturally equivalent maps with a map out of their target gives naturally
equivalent maps. -/
theorem NatEquiv.comp_right {F F' : C ⟶ D} (h : NatEquiv F F') (g : D ⟶ D') :
    NatEquiv (F ≫ g) (F' ≫ g) := by
  have h' := nonempty_hoIso_map ((ihom C).map g) ((natEquiv_iff_vertexIso F F').1 h)
  rw [ihom_map_app_diagramVertex, ihom_map_app_diagramVertex] at h'
  exact h'

/-- Composing two naturally equivalent maps with a map into their source gives naturally
equivalent maps. -/
theorem NatEquiv.comp_left (k : C' ⟶ C) {F F' : C ⟶ D} (h : NatEquiv F F') :
    NatEquiv (k ≫ F) (k ≫ F') := by
  have h' := nonempty_hoIso_map ((pre k).app D) ((natEquiv_iff_vertexIso F F').1 h)
  rw [pre_app_diagramVertex, pre_app_diagramVertex] at h'
  exact h'

/-- Naturally equivalent maps have isomorphic values at every vertex. -/
theorem NatEquiv.vertexIso_app {F F' : C ⟶ D} (h : NatEquiv F F') (c : C _⦋0⦌) :
    D.VertexIso (F.app _ c) (F'.app _ c) :=
  nonempty_hoIso_app_of_diagramVertex h c

/-- The constant maps at two vertices that are isomorphic in the homotopy category of the
target are naturally equivalent. -/
theorem natEquiv_const_of_vertexIso (C : SSet.{u}) {x y : D _⦋0⦌} (h : D.VertexIso x y) :
    NatEquiv (const x : C ⟶ D) (const y) :=
  nonempty_hoIso_diagramVertex_const C h

/-- Out of a simplicial set with a vertex, the constant maps at two objects of a category are
naturally equivalent exactly when the objects are isomorphic. -/
theorem natEquiv_const_nerve_iff {A : Type u} [SmallCategory A] (c : C _⦋0⦌) (x y : A) :
    NatEquiv (const (nerveEquiv.symm x) : C ⟶ nerve A) (const (nerveEquiv.symm y)) ↔
      Nonempty (x ≅ y) := by
  rw [← nonempty_hoIso_nerve_iff]
  refine ⟨fun h => ?_, natEquiv_const_of_vertexIso C⟩
  have h' := h.vertexIso_app c
  have hx : (const (nerveEquiv.symm x) : C ⟶ nerve A).app _ c = nerveEquiv.symm x :=
    const_app_vertex (Y := nerve A) _ _
  have hy : (const (nerveEquiv.symm y) : C ⟶ nerve A).app _ c = nerveEquiv.symm y :=
    const_app_vertex (Y := nerve A) _ _
  rw [hx, hy] at h'
  exact h'

/-- In the category with two objects and exactly one morphism between any two objects, the
two objects are different and isomorphic: as maps out of the point they are naturally
equivalent. -/
theorem natEquiv_const_codiscrete :
    NatEquiv (const (nerveEquiv.symm (Codiscrete.mk false)) : Δ[0] ⟶ nerve (Codiscrete Bool))
      (const (nerveEquiv.symm (Codiscrete.mk true))) :=
  (natEquiv_const_nerve_iff (stdSimplex.obj₀Equiv.symm 0) _ _).2 ⟨Codiscrete.iso _ _⟩

/-- Naturally isomorphic functors give naturally equivalent maps of nerves. -/
theorem natEquiv_nerveMap_of_iso {J K : Type u} [Category.{v} J] [Category.{v} K]
    {F F' : J ⥤ K} (e : F ≅ F') : NatEquiv (nerveMap F) (nerveMap F') := by
  have h := nonempty_hoIso_of_edge _
    (InfinityCat.isInvertibleEdge_mapSimplex_nerveHomotopy e.hom)
  rw [InfinityCat.δ_one_mapSimplex, InfinityCat.δ_zero_mapSimplex,
    InfinityCat.ι₀_nerveHomotopy, InfinityCat.ι₁_nerveHomotopy] at h
  exact h

/-- Between nerves of partially ordered sets, two maps of functors are naturally equivalent
exactly when the functors are equal. -/
theorem natEquiv_nerveMap_iff_of_partialOrder {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (F F' : P ⥤ Q) : NatEquiv (nerveMap F) (nerveMap F') ↔ F = F' := by
  refine ⟨fun h => ?_, fun h => h ▸ natEquiv_refl _⟩
  refine CategoryTheory.Functor.ext (fun p => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  obtain ⟨e⟩ := (nonempty_hoIso_nerve_iff (F.obj p) (F'.obj p)).1
    (h.vertexIso_app (nerveEquiv.symm p))
  exact le_antisymm (leOfHom e.hom) (leOfHom e.inv)

/-- The two vertices of the nerve of `0 < 1`, as maps out of the point, are not naturally
equivalent. -/
theorem not_natEquiv_const_zero_one :
    ¬ NatEquiv (const (nerveEquiv.symm (0 : Fin 2)) : Δ[0] ⟶ nerve (Fin 2))
      (const (nerveEquiv.symm (1 : Fin 2))) := by
  rw [natEquiv_const_nerve_iff (stdSimplex.obj₀Equiv.symm 0)]
  rintro ⟨e⟩
  exact absurd (leOfHom e.inv) (by decide)

/-! ### Localizations of nerves -/

/-- The identity of a simplicial set is a localization at a class of edges exactly when every
edge of the class is invertible. -/
theorem isLocalizationAt_id_iff {X : SSet.{u}} (S : X _⦋1⦌ → Prop) :
    IsLocalizationAt S (𝟙 X) ↔ ∀ e, S e → X.IsInvertibleEdge e := by
  refine ⟨fun h e he => h.1 e he, fun hS => ⟨fun e he => hS e he, fun E _ => ?_⟩⟩
  have hpre : (pre (𝟙 X)).app E = 𝟙 _ := by
    rw [MonoidalClosed.pre_id]
    rfl
  rw [hpre, CategoryTheory.Functor.map_id]
  refine ⟨inferInstanceAs (𝟭 _).Full, inferInstanceAs (𝟭 _).Faithful, fun G => ?_⟩
  refine ⟨fun _ e he => ?_, fun _ => ⟨hoObj G, ⟨Iso.refl _⟩⟩⟩
  obtain ⟨I⟩ := hS e he
  exact ⟨(I.map (homOfVertex G)).ofEq rfl⟩

variable {A : Type u} [Category.{v} A] {W : MorphismProperty A}

/-- The map to a localization sends the morphisms of `W` to invertible edges. -/
theorem NerveLocalization.isInvertibleEdge_loc (L : NerveLocalization A W) {x y : A}
    (f : x ⟶ y) (hf : W f) : L.obj.IsInvertibleEdge (L.loc.app _ (ComposableArrows.mk₁ f)) :=
  L.isLocalization.1 (ComposableArrows.mk₁ f) hf

/-- The two ends of a morphism of `W` become isomorphic in the homotopy category of a
localization. -/
theorem NerveLocalization.vertexIso_loc (L : NerveLocalization A W) {x y : A} (f : x ⟶ y)
    (hf : W f) :
    L.obj.VertexIso (L.loc.app _ (nerveEquiv.symm x)) (L.loc.app _ (nerveEquiv.symm y)) := by
  obtain ⟨I⟩ := L.isLocalization.1 (ComposableArrows.mk₁ f) hf
  let I' : Edge.InvStruct ((nerve.edgeMk f).map L.loc) := I.ofEq rfl
  exact nonempty_hoIso_of_edge _ ⟨I'.inv, I'.inv, ⟨I'.homInvId⟩, ⟨I'.invHomId⟩⟩

/-- The universal property of a localization, on objects: a map from the nerve of `C` to a
quasicategory factors through the localization up to natural equivalence exactly when it sends
the morphisms of `W` to invertible edges. -/
theorem NerveLocalization.exists_natEquiv_loc_comp_iff (L : NerveLocalization A W)
    {E : SSet.{max u v}} (hE : E.Quasicategory) (F : nerve A ⟶ E) :
    (∃ G : L.obj ⟶ E, NatEquiv (L.loc ≫ G) F) ↔
      ∀ ⦃x y : A⦄ (f : x ⟶ y), W f → E.IsInvertibleEdge (F.app _ (ComposableArrows.mk₁ f)) := by
  have key := (L.isLocalization.2 E hE).2.2 (diagramVertex F)
  rw [homOfVertex_diagramVertex_eq] at key
  constructor
  · rintro ⟨G, hG⟩ x y f hf
    have hG' := (natEquiv_iff_vertexIso _ _).1 hG
    rw [← pre_app_diagramVertex] at hG'
    obtain ⟨e⟩ := hG'
    exact key.1 ⟨hoObj (diagramVertex G), ⟨e⟩⟩ (ComposableArrows.mk₁ f) hf
  · intro hF
    obtain ⟨Y, ⟨e⟩⟩ := key.2 fun e he => by
      obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      exact hF f he
    obtain ⟨w, rfl⟩ := exists_hoFunctor_obj_eq _ Y
    refine ⟨homOfVertex w, (natEquiv_iff_vertexIso _ _).2 ?_⟩
    rw [← pre_app_diagramVertex, diagramVertex_homOfVertex_eq]
    exact ⟨e⟩

/-- Two maps from a localization to a quasicategory are naturally equivalent exactly when
their composites with the map from the nerve are. -/
theorem NerveLocalization.natEquiv_loc_comp_iff (L : NerveLocalization A W)
    {E : SSet.{max u v}} (hE : E.Quasicategory) (G G' : L.obj ⟶ E) :
    NatEquiv (L.loc ≫ G) (L.loc ≫ G') ↔ NatEquiv G G' := by
  refine ⟨fun h => ?_, fun h => h.comp_left L.loc⟩
  obtain ⟨hfull, hfaith, -⟩ := L.isLocalization.2 E hE
  have h' := (natEquiv_iff_vertexIso _ _).1 h
  rw [← pre_app_diagramVertex, ← pre_app_diagramVertex] at h'
  obtain ⟨e⟩ := h'
  exact ⟨(hoFunctor.map ((pre L.loc).app E)).toFunctor.preimageIso e⟩

/-- Two maps from a localization to a quasicategory that agree on the nerve are naturally
equivalent. -/
theorem NerveLocalization.natEquiv_of_loc_comp_eq (L : NerveLocalization A W)
    {E : SSet.{max u v}} (hE : E.Quasicategory) {G G' : L.obj ⟶ E}
    (h : L.loc ≫ G = L.loc ≫ G') : NatEquiv G G' :=
  (L.natEquiv_loc_comp_iff hE G G').1 (h ▸ natEquiv_refl _)

/-- Two localizations of the nerve of `C` at `W` are equivalent under the nerve: there are
maps between them in both directions, compatible with the maps from the nerve up to natural
equivalence, whose two composites are naturally equivalent to the identities. -/
theorem NerveLocalization.exists_natEquiv_inverse (L L' : NerveLocalization A W) :
    ∃ (G : L.obj ⟶ L'.obj) (G' : L'.obj ⟶ L.obj), NatEquiv (L.loc ≫ G) L'.loc ∧
      NatEquiv (L'.loc ≫ G') L.loc ∧ NatEquiv (G ≫ G') (𝟙 L.obj) ∧
      NatEquiv (G' ≫ G) (𝟙 L'.obj) := by
  obtain ⟨G, hG⟩ := (L.exists_natEquiv_loc_comp_iff L'.quasicategory L'.loc).2
    fun _ _ f hf => L'.isInvertibleEdge_loc f hf
  obtain ⟨G', hG'⟩ := (L'.exists_natEquiv_loc_comp_iff L.quasicategory L.loc).2
    fun _ _ f hf => L.isInvertibleEdge_loc f hf
  refine ⟨G, G', hG, hG', ?_, ?_⟩
  · refine (L.natEquiv_loc_comp_iff L.quasicategory _ _).1 ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (hG.comp_right G').trans hG'
  · refine (L'.natEquiv_loc_comp_iff L'.quasicategory _ _).1 ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (hG'.comp_right G).trans hG

/-- Naturally equivalent maps out of the nerve of a category send the same morphisms to
invertible edges. -/
theorem NatEquiv.isInvertibleEdge_app {E : SSet.{max u v}} (hE : E.Quasicategory)
    {F F' : nerve A ⟶ E} (h : NatEquiv F F') {x y : A} (f : x ⟶ y)
    (hf : E.IsInvertibleEdge (F.app _ (ComposableArrows.mk₁ f))) :
    E.IsInvertibleEdge (F'.app _ (ComposableArrows.mk₁ f)) := by
  obtain ⟨m⟩ := h
  have key := InfinityCat.LocalizationExistence.invertsEdges_of_iso
    (S := fun e => e = ComposableArrows.mk₁ f) (G := diagramVertex F) (G' := diagramVertex F') m
    (by
      rw [homOfVertex_diagramVertex_eq]
      rintro _ rfl
      exact hf)
  rw [homOfVertex_diagramVertex_eq] at key
  exact key _ rfl

/-- An isomorphism of a category is an invertible edge of its nerve. -/
theorem isInvertibleEdge_nerve_mk₁ {x y : A} (f : x ⟶ y) [IsIso f] :
    (nerve A).IsInvertibleEdge (ComposableArrows.mk₁ f) := by
  obtain ⟨c1⟩ := (nerve.nonempty_compStruct_iff f (inv f) (𝟙 x)).2 (IsIso.hom_inv_id f)
  obtain ⟨c2⟩ := (nerve.nonempty_compStruct_iff (inv f) f (𝟙 y)).2 (IsIso.inv_hom_id f)
  rw [nerve.edgeMk_id] at c1 c2
  exact ⟨(⟨nerve.edgeMk (inv f), c1, c2⟩ : Edge.InvStruct (nerve.edgeMk f)).ofEq rfl⟩

/-- A morphism that becomes invertible in a localization of the nerve of `C` at `W` becomes
invertible in the localization `C[W⁻¹]` of the category. -/
theorem NerveLocalization.isIso_map_Q (L : NerveLocalization A W) {x y : A} (f : x ⟶ y)
    (hf : L.obj.IsInvertibleEdge (L.loc.app _ (ComposableArrows.mk₁ f))) : IsIso (W.Q.map f) := by
  let q : nerve A ⟶ nerve W.Localization :=
    { app _ := ↾fun X => (W.Q.mapComposableArrows _).obj X }
  have happ : ∀ {x y : A} (g : x ⟶ y), q.app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
      ComposableArrows.mk₁ (W.Q.map g) := fun g =>
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨G, hG⟩ := (L.exists_natEquiv_loc_comp_iff (E := nerve W.Localization) inferInstance
    q).2 fun x y g hg => by
      have : IsIso (W.Q.map g) := W.Q_inverts g hg
      exact happ g ▸ isInvertibleEdge_nerve_mk₁ (W.Q.map g)
  have key := hG.isInvertibleEdge_app inferInstance f (by
    obtain ⟨I⟩ := hf
    exact ⟨(I.map G).ofEq rfl⟩)
  exact isIso_of_isInvertibleEdge_nerve_mk₁ _ (happ f ▸ key)

/-- The identity of the nerve of `C` is a localization at `W` exactly when every morphism of
`W` is an isomorphism. -/
theorem exists_nerveLocalization_id_iff (W : MorphismProperty A) :
    (∃ L : NerveLocalization A W,
        (⟨L.obj, L.loc⟩ : Σ X : SSet.{max u v}, (nerve A ⟶ X)) = ⟨nerve A, 𝟙 _⟩) ↔
      W ≤ MorphismProperty.isomorphisms A := by
  constructor
  · rintro ⟨⟨obj, qc, loc, hloc⟩, h⟩ x y f hf
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h2
    exact isIso_of_isInvertibleEdge_nerve_mk₁ f (hloc.1 (ComposableArrows.mk₁ f) hf)
  · intro hW
    refine ⟨⟨nerve A, inferInstance, 𝟙 _, (isLocalizationAt_id_iff _).2 fun e he => ?_⟩, rfl⟩
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have : IsIso f := hW f he
    exact isInvertibleEdge_nerve_mk₁ f

/-- The identity of the nerve of `0 < 1` is a localization at the empty class of morphisms. -/
theorem exists_nerveLocalization_id_bot :
    ∃ L : NerveLocalization (Fin 2) ⊥,
      (⟨L.obj, L.loc⟩ : Σ X : SSet.{0}, (nerve (Fin 2) ⟶ X)) = ⟨nerve (Fin 2), 𝟙 _⟩ :=
  (exists_nerveLocalization_id_iff _).2 bot_le

/-- The identity of the nerve of `0 < 1` is not a localization at the class of all
morphisms. -/
theorem not_exists_nerveLocalization_id_top :
    ¬ ∃ L : NerveLocalization (Fin 2) ⊤,
      (⟨L.obj, L.loc⟩ : Σ X : SSet.{0}, (nerve (Fin 2) ⟶ X)) = ⟨nerve (Fin 2), 𝟙 _⟩ := by
  rw [exists_nerveLocalization_id_iff]
  intro h
  have : IsIso (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1) := h _ trivial
  exact absurd (leOfHom (inv (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1))) (by decide)

/-- The vertex `0` of the nerve of `0 < 1` is not a localization of the category with one
object and one morphism: the identity of the nerve of `0 < 1` and its constant map at `0`
agree at that vertex, and they are not naturally equivalent. -/
theorem not_exists_nerveLocalization_vertex :
    ¬ ∃ L : NerveLocalization (Fin 1) ⊥,
      (⟨L.obj, L.loc⟩ : Σ X : SSet.{0}, (nerve (Fin 1) ⟶ X)) =
        ⟨nerve (Fin 2), const (nerveEquiv.symm (0 : Fin 2))⟩ := by
  rintro ⟨⟨obj, qc, loc, hloc⟩, h⟩
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h2
  have h3 := (NerveLocalization.natEquiv_of_loc_comp_eq ⟨_, qc, _, hloc⟩ qc (G := 𝟙 _)
    (G' := const (nerveEquiv.symm (0 : Fin 2))) ((Category.comp_id _).trans
      (comp_const (Z := nerve (Fin 2)) _ _).symm)).vertexIso_app (nerveEquiv.symm (1 : Fin 2))
  have h1 : (const (nerveEquiv.symm (0 : Fin 2)) : nerve (Fin 2) ⟶ nerve (Fin 2)).app (op ⦋0⦌)
      (nerveEquiv.symm (1 : Fin 2)) = nerveEquiv.symm (0 : Fin 2) :=
    const_app_vertex (Y := nerve (Fin 2)) _ _
  rw [h1] at h3
  obtain ⟨e⟩ := (nonempty_hoIso_nerve_iff (1 : Fin 2) 0).1 h3
  exact absurd (leOfHom e.hom) (by decide)

/-- The map of the nerve of `0 < 1` to the point is a localization at the arrow `0 ⟶ 1`: the
arrow is collapsed, and the maps out of the point are, up to natural equivalence, the maps out
of the nerve of `0 < 1` that send the arrow to an invertible edge. -/
theorem exists_nerveLocalization_collapse :
    ∃ L : NerveLocalization (Fin 2) ⊤,
      (⟨L.obj, L.loc⟩ : Σ X : SSet.{0}, (nerve (Fin 2) ⟶ X)) = ⟨nerve (Fin 1), arrowToPoint⟩ := by
  refine ⟨⟨nerve (Fin 1), inferInstance, arrowToPoint, ?_⟩, rfl⟩
  exact isLocalizationAt_collapse

/-- The map of the nerve of `0 < 1` to the point is no localization at the empty class: the
identity of the nerve of `0 < 1` does not factor through the point. -/
theorem not_exists_nerveLocalization_collapse_bot :
    ¬ ∃ L : NerveLocalization (Fin 2) ⊥,
      (⟨L.obj, L.loc⟩ : Σ X : SSet.{0}, (nerve (Fin 2) ⟶ X)) = ⟨nerve (Fin 1), arrowToPoint⟩ := by
  rintro ⟨⟨obj, qc, loc, hloc⟩, h⟩
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h2
  obtain ⟨G, hG⟩ := (NerveLocalization.exists_natEquiv_loc_comp_iff
    (W := (⊥ : MorphismProperty (Fin 2))) ⟨_, qc, _, hloc⟩ (E := nerve (Fin 2)) inferInstance
    (𝟙 _)).2 fun _ _ _ hf => hf.elim
  have hc : (arrowToPoint ≫ G).app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2)) =
      (arrowToPoint ≫ G).app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2)) := rfl
  obtain ⟨e⟩ := (nonempty_hoIso_nerve_iff (0 : Fin 2) 1).1 (by
    obtain ⟨a⟩ := hG.vertexIso_app (nerveEquiv.symm (0 : Fin 2))
    obtain ⟨b⟩ := hG.vertexIso_app (nerveEquiv.symm (1 : Fin 2))
    exact ⟨(a.symm ≪≫ eqToIso (congrArg (hoFunctor.obj.equiv _).symm hc)) ≪≫ b⟩)
  exact absurd (leOfHom e.inv) (by decide)

end SSet

/-!
## Geometric fixed points

The geometric fixed points in coordinates are the fixed points of `X(V)` for the regular
representation `V`, and for the group of order two they lose points that the underlying spectrum and
the fixed points of the group action alone keep; for the trivial subgroup they are the underlying
spectrum. The `∞`-category of genuine spectra exists and is not the nerve itself: the line with
trivial action is equivalent to the point. It inverts exactly the maps that all geometric fixed
points send to stable equivalences, and the geometric fixed points are defined on it.
-/

noncomputable section

namespace OrthogonalSpectrum

open CategoryTheory SignModel Matrix Simplicial

universe u

/-- A map is an equivalence of genuine spectra exactly when, for every subgroup, the induced map
of the fixed points at the multiples of its regular representation is a stable equivalence. -/
theorem genuineEquivalences_iff {G : Type*} [Group G] [Finite G] {X Y : GSpectrum.{u} G}
    (f : X ⟶ Y) :
    genuineEquivalences G f ↔ ∀ H : Subgroup G,
      stableEquivalences ((fixedPointFunctor H).map ((Action.res _ H.subtype).map f)) :=
  Iff.rfl

/-- The orthogonal matrix whose `j`-th column is the `j`-th vector of an orthonormal family of
`N` vectors in `ℝᴺ`. -/
def frame {N : ℕ} (v : {v : Fin N → EuclideanSpace ℝ (Fin N) // Orthonormal ℝ v}) :
    Matrix.orthogonalGroup (Fin N) ℝ :=
  ⟨fun i j => v.1 j i, (Matrix.mem_orthogonalGroup_iff' _ _).2 (Matrix.ext fun i j => by
    have h := orthonormal_iff_ite.1 v.2 i j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    change ∑ k, v.1 i k * v.1 j k = (1 : Matrix (Fin N) (Fin N) ℝ) i j
    rw [Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _)⟩

/-- The standard basis of `ℝᴺ` as an orthonormal family. -/
def stdFrame (N : ℕ) : {v : Fin N → EuclideanSpace ℝ (Fin N) // Orthonormal ℝ v} :=
  ⟨EuclideanSpace.basisFun (Fin N) ℝ, (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal⟩

/-- The frame of the standard basis is the identity. -/
theorem frame_stdFrame (N : ℕ) : frame (stdFrame N) = 1 := Subtype.ext (Matrix.ext fun i j => by
  simp [frame, stdFrame, PiLp.single_apply, Matrix.one_apply])

/-- `X(ℝᴺ) = L(ℝᴺ, ℝᴺ)₊ ∧_{O(N)} X_N` is `X_N`: the class of a frame and a point goes to the
action of the frame on the point. -/
theorem exists_spaceAt_homeomorph (X : OrthogonalSpectrum.{0}) (N : ℕ) :
    ∃ e : Quot (SpaceAtRel (EuclideanSpace ℝ (Fin N)) X N) ≃ₜ X.X N,
      e (Quot.mk _ (.inr (), X.base N)) = X.base N ∧
      ∀ (v : {v : Fin N → EuclideanSpace ℝ (Fin N) // Orthonormal ℝ v}) (x : X.X N),
        e (Quot.mk _ (.inl v, x)) = X.act N (frame v) x := by
  let F : ({v : Fin N → EuclideanSpace ℝ (Fin N) // Orthonormal ℝ v} ⊕ Unit) × X.X N → X.X N :=
    fun p => p.1.elim (fun v => X.act N (frame v) p.2) (fun _ => X.base N)
  have hF : ∀ p q, SpaceAtRel (EuclideanSpace ℝ (Fin N)) X N p q → F p = F q := by
    rintro p q (⟨p, q, hp, hq⟩ | ⟨v, w, A, x, hw⟩)
    · have hb : ∀ r : _ × X.X N, (r.1 = .inr () ∨ r.2 = X.base N) → F r = X.base N := by
        rintro ⟨v | v, x⟩ hr
        · rcases hr with hr | rfl
          · exact absurd hr Sum.inl_ne_inr
          · exact X.act_base N _
        · rfl
      rw [hb p hp, hb q hq]
    · change X.act N (frame w) x = X.act N (frame v) (X.act N A x)
      rw [← X.act_mul, show frame w = frame v * A from Subtype.ext (Matrix.ext fun i j => by
        change w.1 j i = ((frame v).1 * A.1) i j
        rw [hw, Matrix.mul_apply]
        simp [frame, Finset.sum_apply, mul_comm])]
  have hcont : Continuous F := by
    have hframe : Continuous (frame (N := N)) :=
      Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j =>
        (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp
          ((continuous_apply j).comp continuous_subtype_val)) _
    refine (Homeomorph.sumProdDistrib).symm.comp_continuous_iff'.1 ?_
    refine continuous_sum_dom.2 ⟨?_, continuous_const⟩
    exact (X.continuous_act N).comp ((hframe.comp continuous_fst).prodMk continuous_snd)
  refine ⟨{ toFun := Quot.lift F hF
            invFun := fun x => Quot.mk _ (.inl (stdFrame N), x)
            left_inv := Quot.ind ?_
            right_inv := fun x => by
              change X.act N (frame (stdFrame N)) x = x
              rw [frame_stdFrame, X.act_one]
            continuous_toFun := continuous_quot_lift hF hcont
            continuous_invFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_id) },
    rfl, fun v x => rfl⟩
  rintro ⟨v | v, x⟩
  · refine (Quot.sound (.balance (stdFrame N) v (frame v) x (funext fun j => ?_))).symm
    ext i
    simp [frame, stdFrame, Finset.sum_apply, Pi.single_apply]
  · exact Quot.sound (.collapse _ _ (.inr rfl) (.inl rfl))

/-- The regular action of `G` on the coordinates of `ℝⁿ ⊗ ρ_G`, by isometries. -/
def regularRep (G : Type) [Group G] [Finite G] (n : ℕ) :
    G →* (EuclideanSpace ℝ (Fin (n * Nat.card G)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n * Nat.card G))) where
  toFun g := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (regularPerm G n g).symm
  map_one' := LinearIsometryEquiv.ext fun v => PiLp.ext fun j => by
    simp [regularPerm]
  map_mul' g h := LinearIsometryEquiv.ext fun v => PiLp.ext fun j => by
    simp [regularPerm, LinearIsometryEquiv.coe_mul, _root_.mul_inv_rev, Prod.map_map,
      Function.comp_def]

/-- The levels of the geometric fixed points are the fixed points of `X(ℝⁿ ⊗ ρ_G)`, the space
`L(ℝᴺ, ℝⁿ ⊗ ρ_G)₊ ∧_{O(N)} X_N` with `G` acting diagonally, `N = n|G|`. -/
theorem exists_levelSpace_homeomorph_spaceAt (G : Type) [Group G] [Finite G]
    (X : GSpectrum.{0} G) (n : ℕ) :
    Nonempty (levelSpace G X n ≃ₜ
      {q : X.V.spaceAt (EuclideanSpace ℝ (Fin (n * Nat.card G))) //
        ∀ g, GSpectrum.spaceAtAct _ X (regularRep G n) g q = q}) := by
  obtain ⟨N, hN⟩ : ∃ N, N = n * Nat.card G := ⟨_, rfl⟩
  have key : ∀ (k : ℕ) (h : n * Nat.card G = k),
      ∀ T : G → Quot (SpaceAtRel (EuclideanSpace ℝ (Fin (n * Nat.card G))) X.V k) →
        Quot (SpaceAtRel (EuclideanSpace ℝ (Fin (n * Nat.card G))) X.V k),
      (∀ g p, T g (Quot.mk _ p) = Quot.mk _ (p.1.map (fun v => ⟨regularRep G n g ∘ v.1,
        v.2.comp_linearIsometryEquiv (regularRep G n g)⟩) id, (X.ρ g).f _ p.2)) →
      Nonempty (levelSpace G X n ≃ₜ
        {q : Quot (SpaceAtRel (EuclideanSpace ℝ (Fin (n * Nat.card G))) X.V k) //
          ∀ g, T g q = q}) := by
    rintro k rfl T hT
    obtain ⟨e, he₀, he⟩ := exists_spaceAt_homeomorph X.V (n * Nat.card G)
    have hcomm : ∀ g q, e (T g q) =
        X.V.act _ (regularMatrix G n g) ((X.ρ g).f _ (e q)) := by
      intro g
      refine Quot.ind ?_
      rintro ⟨v | v, x⟩
      · rw [hT, he, Sum.map_inl, he, (X.ρ g).f_act, ← X.V.act_mul]
        refine congrArg (fun A => X.V.act _ A ((X.ρ g).f _ x)) (Subtype.ext (Matrix.ext ?_))
        intro i j
        change (regularRep G n g (v.1 j)) i =
          ((regularPerm G n g).permMatrix ℝ *ᵥ fun k => v.1 j k) i
        rw [Matrix.permMatrix_mulVec]
        simp [regularRep]
      · rw [hT]
        have hb : ∀ y : X.V.X (n * Nat.card G),
            e (Quot.mk _ (.inr v, y)) = X.V.base _ := fun y =>
          (congrArg e (Quot.sound (.collapse _ _ (.inl rfl) (.inl rfl)))).trans he₀
        rw [hb, Sum.map_inr, id_eq, hb, (X.ρ g).f_base, X.V.act_base]
    exact ⟨(e.subtype fun q => by
      simp only [← e.injective.eq_iff, hcomm]).symm⟩
  exact key _ (by simp) _ fun g p => rfl

/-- For `C₂` and the sign spectrum with trivial action, level one of the geometric fixed points
is one point: the two other points are moved through the regular representation. -/
theorem subsingleton_geometricFixedPoints_sign :
    Subsingleton (((geometricFixedPointsAt (⊤ : Subgroup (Multiplicative (ZMod 2)))).obj
      (signGSpectrum _)).X 1) := by
  have hG : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  refine ⟨fun y y' => Subtype.ext ?_⟩
  exact (eq_none_of_fixed hG y.2).trans (eq_none_of_fixed hG y'.2).symm

/-- The underlying spectrum keeps three points there. -/
theorem not_subsingleton_forget_sign :
    ¬ Subsingleton (((Action.forget OrthogonalSpectrum.{0} (Multiplicative (ZMod 2))).obj
      (signGSpectrum _)).X 1) :=
  fun h => Bool.false_ne_true (Option.some_injective _ (h.elim (some false) (some true)))

/-- A map that is a weak homotopy equivalence at every level is a stable equivalence. -/
theorem stableEquivalences_of_levelwise {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y)
    (hf : MatrixGroupSpectrum.levelWeakHomotopyEquivalences f) : stableEquivalences f := by
  intro E _
  have := Localization.inverts MatrixGroupSpectrum.levelWeakHomotopyEquivalences.Q
    MatrixGroupSpectrum.levelWeakHomotopyEquivalences f hf
  exact (isIso_iff_coyoneda_map_bijective _).1 this _

/-- The map from the line with trivial action to the point is an equivalence and no isomorphism. -/
theorem exists_equivalence_not_isIso {G : Type} [Group G] [Finite G] :
    ∃ (X Y : GSpectrum.{0} G) (f : X ⟶ Y), genuineEquivalences G f ∧ ¬ IsIso f := by
  let q : const ℝ 0 ⟶ const PUnit PUnit.unit :=
    { f := fun _ _ => PUnit.unit
      continuous_f := fun _ => continuous_const
      f_base := fun _ => rfl
      f_act := fun _ _ _ => rfl
      f_σ := fun _ _ _ _ _ _ => Subsingleton.elim (α := PUnit) _ _ }
  let f : Action.trivial G (const ℝ 0) ⟶ Action.trivial G (const PUnit PUnit.unit) :=
    ⟨q, fun _ => (Category.id_comp q).trans (Category.comp_id q).symm⟩
  refine ⟨_, _, f,
    (genuineEquivalences_iff f).2 fun H => stableEquivalences_of_levelwise _ fun n => ?_,
    fun _ => ?_⟩
  · let X := (Action.res _ H.subtype).obj (Action.trivial G (const ℝ 0))
    let Y := (Action.res _ H.subtype).obj (Action.trivial G (const PUnit PUnit.unit))
    let e : levelSpace H X n ≃ₜ ℝ :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, fun _ => rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk continuous_id _ }
    let d : levelSpace H Y n ≃ₜ PUnit :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, fun _ => rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk continuous_id _ }
    have : ContractibleSpace (levelSpace H X n) := e.contractibleSpace
    have : ContractibleSpace (levelSpace H Y n) := d.contractibleSpace
    exact @ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace (levelSpace H X n)
      (levelSpace H Y n) _ _ ‹_› ‹_› _
  · have hinv := congrArg (fun φ => φ.hom.f 0 (1 : ℝ)) (IsIso.hom_inv_id f)
    have hinv' := congrArg (fun φ => φ.hom.f 0 (0 : ℝ)) (IsIso.hom_inv_id f)
    exact @one_ne_zero ℝ _ _ _ (hinv.symm.trans hinv')

/-- Genuine spectra exist for every finite group. -/
theorem exists_genuineSpectra (G : Type*) [Group G] [Finite G] :
    Nonempty (GenuineSpectra.{u} G) := by
  obtain ⟨L, i, hL, hi⟩ := InfinityCat.exists_isLocalizationAt
    (X := nerve (GSpectrum.{u} G))
    (fun e : ComposableArrows (GSpectrum.{u} G) 1 => genuineEquivalences G e.hom)
  exact ⟨⟨L, hL, i, hi⟩⟩

/-- The class of equivalences is saturated: it holds every map that becomes invertible in the
localization of the category of orthogonal `G`-spectra at the class. -/
theorem genuineEquivalences_of_isIso {G : Type*} [Group G] [Finite G] {X Y : GSpectrum.{u} G}
    (f : X ⟶ Y) (h : IsIso ((genuineEquivalences G).Q.map f)) : genuineEquivalences G f := by
  intro H E hE
  let F := geometricFixedPointsAt H ⋙ MatrixGroupSpectrum.levelWeakHomotopyEquivalences.Q ⋙
      (yoneda.obj (MatrixGroupSpectrum.levelWeakHomotopyEquivalences.Q.obj E)).rightOp
  have hiff : ∀ {X Y : GSpectrum.{u} G} (g : X ⟶ Y), IsIso (F.map g) ↔
      Function.Bijective fun k : MatrixGroupSpectrum.levelWeakHomotopyEquivalences.Q.obj
        ((geometricFixedPointsAt H).obj Y) ⟶
          MatrixGroupSpectrum.levelWeakHomotopyEquivalences.Q.obj E =>
        MatrixGroupSpectrum.levelWeakHomotopyEquivalences.Q.map
          ((geometricFixedPointsAt H).map g) ≫ k := fun g => by
    rw [← isIso_unop_iff, isIso_iff_bijective]
    rfl
  have hF : (genuineEquivalences G).IsInvertedBy F := fun X Y g hg => (hiff g).2 (hg H E hE)
  exact (hiff f).1 ((NatIso.isIso_map_iff (Localization.fac F hF (genuineEquivalences G).Q) f).1
    (inferInstanceAs (IsIso ((Localization.lift F hF (genuineEquivalences G).Q).map
      ((genuineEquivalences G).Q.map f)))))

/-- Genuine spectra invert exactly the maps that the geometric fixed points under every subgroup
send to stable equivalences. -/
theorem genuineSpectra_isInvertibleEdge_iff {G : Type*} [Group G] [Finite G]
    (L : GenuineSpectra.{u} G) {X Y : GSpectrum.{u} G} (f : X ⟶ Y) :
    L.obj.IsInvertibleEdge (L.loc.app _ (ComposableArrows.mk₁ f)) ↔
      ∀ H : Subgroup G, stableEquivalences ((geometricFixedPointsAt H).map f) :=
  ⟨fun h => genuineEquivalences_of_isIso f (L.isIso_map_Q f h), L.isInvertibleEdge_loc f⟩

/-- The geometric fixed points under the trivial subgroup are the underlying spectrum. -/
theorem nonempty_geometricFixedPointsAt_bot_iso (G : Type*) [Group G] :
    Nonempty (geometricFixedPointsAt.{u} (⊥ : Subgroup G) ≅
      Action.forget OrthogonalSpectrum.{u} G) :=
  ⟨Functor.isoWhiskerLeft _ fixedPointFunctorIso⟩

/-- A map that genuine spectra invert is a stable equivalence of the underlying spectra. -/
theorem stableEquivalences_of_genuineSpectra {G : Type*} [Group G] [Finite G]
    (L : GenuineSpectra.{u} G) {X Y : GSpectrum.{u} G} (f : X ⟶ Y)
    (h : L.obj.IsInvertibleEdge (L.loc.app _ (ComposableArrows.mk₁ f))) :
    stableEquivalences f.hom := by
  obtain ⟨e⟩ := nonempty_geometricFixedPointsAt_bot_iso.{u} G
  exact (stableEquivalences.arrow_mk_iso_iff (Arrow.isoOfNatIso e (Arrow.mk f))).1
    ((genuineSpectra_isInvertibleEdge_iff L f).1 h ⊥)

/-- The geometric fixed points are defined on genuine spectra: for every subgroup `H` there is a
map `Φ^H` from genuine `G`-spectra to the localization of orthogonal spectra at the stable
equivalences that extends the point-set functor. -/
theorem exists_geometricFixedPoints_genuineSpectra {G : Type} [Group G] [Finite G]
    (L : GenuineSpectra.{u} G)
    (Sp : SSet.NerveLocalization OrthogonalSpectrum.{u} stableEquivalences) (H : Subgroup G) :
    ∃ Φ : L.obj ⟶ Sp.obj,
      SSet.NatEquiv (L.loc ≫ Φ) (nerveMap (geometricFixedPointsAt H) ≫ Sp.loc) :=
  (L.exists_natEquiv_loc_comp_iff Sp.quasicategory _).2 fun _ _ f hf =>
    (congrArg (fun e => Sp.obj.IsInvertibleEdge (Sp.loc.app (Opposite.op ⦋1⦌) e))
      (nerveMap_app_mk₁ (geometricFixedPointsAt H) f)).mpr (Sp.isInvertibleEdge_loc _ (hf H))

/-- The nerve of orthogonal `G`-spectra is not itself the category of genuine spectra. -/
theorem not_exists_genuineSpectra_id {G : Type} [Group G] [Finite G] :
    ¬ ∃ L : GenuineSpectra.{0} G,
      (⟨L.obj, L.loc⟩ : Σ X : SSet.{1}, (nerve (GSpectrum.{0} G) ⟶ X)) =
        ⟨nerve (GSpectrum.{0} G), 𝟙 _⟩ := by
  rw [SSet.exists_nerveLocalization_id_iff]
  intro h
  obtain ⟨X, Y, f, hf, hni⟩ := exists_equivalence_not_isIso (G := G)
  exact hni (h f hf)

end OrthogonalSpectrum

end
