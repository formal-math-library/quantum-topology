import Canon.FactorizationHomology.FramedExcision
import Canon.Lemmas.ComplementaryLemmas.FramingTheory.FamilyClass
import Canon.Lemmas.InfinityCat.ClassesOver
import Canon.Lemmas.InfinityCat.RightFibrationSpheres

/-!
# Framings of a disjoint union

Open balls are connected, so the open balls of a disjoint union are those of its two parts.  Hence a
framing of a disjoint union of manifolds is a pair of framings of the two parts, for every kind of
framings that are local.

## Main results

* `ComplementaryLemmas.DisjointUnion.exists_framing`: two framings of the parts are the restrictions of a
  framing of the disjoint union.
* `ComplementaryLemmas.DisjointUnion.exists_edge_framing`: this framing is unique, up to a path.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat FactorizationHomology

noncomputable section

namespace ComplementaryLemmas.DisjointUnion

open PointFamilies

section Nerve

variable {C C₁ C₂ : Type u} [Category.{v} C] [Category.{v} C₁] [Category.{v} C₂]

/-- A functor whose values are values of a fully faithful functor factors through it. -/
theorem exists_comp_eq_of_fullyFaithful {J : Type*} [Category* J] (F : C₁ ⥤ C) [F.Full]
    [F.Faithful] (σ : J ⥤ C) (h : ∀ j, ∃ c, F.obj c = σ.obj j) : ∃ τ : J ⥤ C₁, τ ⋙ F = σ := by
  choose c hc using h
  exact ⟨{ obj := c
           map := fun f => F.preimage (eqToHom (hc _) ≫ σ.map f ≫ eqToHom (hc _).symm)
           map_id := fun _ => F.map_injective (by simp)
           map_comp := fun _ _ => F.map_injective (by simp) },
    CategoryTheory.Functor.ext hc fun _ _ _ => by simp⟩

/-- A faithful functor that is injective on objects can be cancelled. -/
theorem eq_of_comp_eq {J : Type*} [Category* J] {F : C₁ ⥤ C} [F.Faithful]
    (hF : Function.Injective F.obj) {τ τ' : J ⥤ C₁} (h : τ ⋙ F = τ' ⋙ F) : τ = τ' := by
  refine CategoryTheory.Functor.ext (fun j => hF (Functor.congr_obj h j)) fun i j f =>
    F.map_injective ?_
  simpa [eqToHom_map] using Functor.congr_hom h f

/-- The nerve of a category that is the disjoint union of two others. -/
theorem bijective_nerveMap_app {F₁ : C₁ ⥤ C} {F₂ : C₂ ⥤ C} [F₁.Full] [F₁.Faithful] [F₂.Full]
    [F₂.Faithful] (hF : Function.Bijective (Sum.elim F₁.obj F₂.obj))
    (h₁ : ∀ x y, IsEmpty (F₁.obj x ⟶ F₂.obj y)) (h₂ : ∀ x y, IsEmpty (F₂.obj y ⟶ F₁.obj x))
    (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (Sum.elim ((nerveMap F₁).app n) ((nerveMap F₂).app n)) := by
  have i₁ : Function.Injective F₁.obj := hF.1.comp Sum.inl_injective
  have i₂ : Function.Injective F₂.obj := hF.1.comp Sum.inr_injective
  constructor
  · rintro (σ | σ) (τ | τ) h
    · exact congrArg Sum.inl (eq_of_comp_eq i₁ (h : σ ⋙ F₁ = τ ⋙ F₁))
    · exact absurd (hF.1 (a₁ := .inl (σ.obj 0)) (a₂ := .inr (τ.obj 0))
        (Functor.congr_obj (h : σ ⋙ F₁ = τ ⋙ F₂) 0)) Sum.inl_ne_inr
    · exact absurd (hF.1 (a₁ := .inr (σ.obj 0)) (a₂ := .inl (τ.obj 0))
        (Functor.congr_obj (h : σ ⋙ F₂ = τ ⋙ F₁) 0)) Sum.inr_ne_inl
    · exact congrArg Sum.inr (eq_of_comp_eq i₂ (h : σ ⋙ F₂ = τ ⋙ F₂))
  · intro (σ : ComposableArrows C _)
    obtain ⟨c | c, hc⟩ := hF.2 (σ.obj 0)
    · obtain ⟨τ, hτ⟩ := exists_comp_eq_of_fullyFaithful F₁ σ fun j => by
        obtain ⟨d | d, hd⟩ := hF.2 (σ.obj j)
        · exact ⟨d, hd⟩
        · exact ((h₁ c d).false (eqToHom hc ≫ σ.map (homOfLE (Fin.zero_le j)) ≫
            eqToHom hd.symm)).elim
      exact ⟨.inl τ, hτ⟩
    · obtain ⟨τ, hτ⟩ := exists_comp_eq_of_fullyFaithful F₂ σ fun j => by
        obtain ⟨d | d, hd⟩ := hF.2 (σ.obj j)
        · exact ((h₂ d c).false (eqToHom hc ≫ σ.map (homOfLE (Fin.zero_le j)) ≫
            eqToHom hd.symm)).elim
        · exact ⟨d, hd⟩
      exact ⟨.inr τ, hτ⟩

end Nerve

section Balls

variable {n : ℕ} {A B M : Mfld.{u} n} (i : A ⟶ M) (j : B ⟶ M)

/-- The open balls of a manifold that is embedded in `M`, as open balls of `M`. -/
def ballMap : (openBalls n A).FullSubcategory ⥤ (openBalls n M).FullSubcategory :=
  (openBalls n M).lift ((openBalls n A).ι ⋙ Over.map i) fun U => U.property

theorem mono_of_embedding : Mono i :=
  ⟨fun _ _ h => Subtype.ext (ContinuousMap.ext fun x => i.2.injective
    (congrArg (fun φ : _ ⟶ M => φ.1 x) h))⟩

/-- Every morphism of balls of the ambient manifold is one of the embedded manifold. -/
def fullyFaithfulBallMap : (ballMap i).FullyFaithful where
  preimage {_ _} g := ObjectProperty.homMk (Over.homMk g.hom.left
    (have := mono_of_embedding i
     (cancel_mono i).1 ((Category.assoc _ _ _).trans (Over.w g.hom))))

instance full_ballMap : (ballMap i).Full :=
  (fullyFaithfulBallMap i).full

instance faithful_ballMap : (ballMap i).Faithful :=
  (fullyFaithfulBallMap i).faithful

/-- Different open balls of an embedded manifold are different open balls of the ambient one. -/
theorem ballMap_obj_injective : Function.Injective (ballMap i).obj := by
  rintro ⟨⟨L, ⟨⟨⟩⟩, f⟩, hf⟩ ⟨⟨L', ⟨⟨⟩⟩, f'⟩, hf'⟩ h
  have h' := congrArg ObjectProperty.FullSubcategory.obj h
  obtain rfl : L = L' := congrArg Comma.left h'
  have := mono_of_embedding i
  obtain rfl : f = f' := (cancel_mono i).1 (eq_of_heq (Comma.mk.inj h').2.2)
  rfl

variable {i j}

/-- An open ball of the ambient manifold that meets a part of it lies in this part. -/
theorem exists_ballMap_obj_eq (hi : IsClopen (Set.range i.1)) (U : (openBalls n M).FullSubcategory)
    (x : U.obj.left) (hx : U.obj.hom.1 x ∈ Set.range i.1) : ∃ V, (ballMap i).obj V = U := by
  obtain ⟨⟨L, ⟨⟨⟩⟩, (f : L ⟶ M)⟩, hU⟩ := U
  obtain ⟨e⟩ := id hU
  have : PreconnectedSpace L := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  have h (y : L) : ∃ a, i.1 a = f.1 y :=
    (isPreconnected_range f.1.continuous).subset_isClopen hi ⟨_, ⟨x, rfl⟩, hx⟩ ⟨y, rfl⟩
  choose g hg using h
  have hc : Continuous g := i.2.continuous_iff.2 (f.1.continuous.congr fun y => (hg y).symm)
  let g' : L ⟶ A := ⟨⟨g, hc⟩, .of_comp hc i.1.continuous ((funext hg : i.1 ∘ g = f.1) ▸ f.2)⟩
  exact ⟨⟨Over.mk g', hU⟩, ObjectProperty.FullSubcategory.ext (congrArg (fun φ : L ⟶ M => Over.mk φ)
    (Subtype.ext (ContinuousMap.ext hg) : g' ≫ i = f))⟩

variable (hij : IsHomeomorph (Sum.elim i.1 j.1))

include hij

theorem isEmpty_ballMap_hom (U : (openBalls n A).FullSubcategory)
    (V : (openBalls n B).FullSubcategory) : IsEmpty ((ballMap i).obj U ⟶ (ballMap j).obj V) :=
  ⟨fun f => by
    obtain ⟨e⟩ := U.property
    have h := congrArg (fun φ : U.obj.left ⟶ M => φ.1 (e.symm 0)) (Over.w f.hom)
    exact absurd (hij.injective (a₁ := .inr _) (a₂ := .inl _) h) Sum.inr_ne_inl⟩

theorem isClopen_range_left : IsClopen (Set.range i.1) := by
  have h : Set.range i.1 = Sum.elim i.1 j.1 '' Set.range Sum.inl := by
    rw [← Set.range_comp, Sum.elim_comp_inl]
  exact h ▸ ⟨hij.isClosedMap _ isClopen_range_inl.1, hij.isOpenMap _ isClopen_range_inl.2⟩

theorem isHomeomorph_swap : IsHomeomorph (Sum.elim j.1 i.1) := by
  have := hij.comp (Homeomorph.sumComm B A).isHomeomorph
  convert this using 1
  exact funext fun x => by cases x <;> rfl

/-- The open balls of a disjoint union are the open balls of its two parts. -/
theorem bijective_ballMap_obj :
    Function.Bijective (Sum.elim (ballMap i).obj (ballMap j).obj) := by
  refine ⟨?_, fun U => ?_⟩
  · rintro (U | U) (V | V) h
    · exact congrArg Sum.inl (ballMap_obj_injective i h)
    · exact ((isEmpty_ballMap_hom hij U V).false (eqToHom h)).elim
    · exact ((isEmpty_ballMap_hom hij V U).false (eqToHom h.symm)).elim
    · exact congrArg Sum.inr (ballMap_obj_injective j h)
  · obtain ⟨e⟩ := U.property
    obtain ⟨a | b, h⟩ := hij.surjective (U.obj.hom.1 (e.symm 0))
    · obtain ⟨V, hV⟩ := exists_ballMap_obj_eq (isClopen_range_left hij) U _ ⟨a, h⟩
      exact ⟨.inl V, hV⟩
    · obtain ⟨V, hV⟩ := exists_ballMap_obj_eq (isClopen_range_left (isHomeomorph_swap hij)) U _
        ⟨b, h⟩
      exact ⟨.inr V, hV⟩

/-- The nerve of the open balls of a disjoint union is a disjoint union. -/
theorem bijective_nerveMap_ballMap_app (m : SimplexCategoryᵒᵖ) : Function.Bijective
    (Sum.elim ((nerveMap (ballMap i)).app m) ((nerveMap (ballMap j)).app m)) :=
  bijective_nerveMap_app (bijective_ballMap_obj hij) (isEmpty_ballMap_hom hij)
    (fun U V => isEmpty_ballMap_hom (isHomeomorph_swap hij) V U) m

end Balls

section Families

variable {n : ℕ} {A B M : Mfld.{u} n} {i : A ⟶ M} {j : B ⟶ M}

variable (hij : IsHomeomorph (Sum.elim i.1 j.1)) {X : SSet.{u + 1}}
  {q : X ⟶ (underlying (MfldOp.proj.{u} n) : SSet.{u + 1})} (hq : InfinityCat.IsRightFibration q)
  (hl : ∀ N : Mfld.{u} n, SSet.IsLocalAlong
    (Over.homMk (nerveMap (openBalls n N).ι) :
      Over.mk (nerveMap (openBalls n N).ι ≫ embeddedManifolds n N) ⟶
        Over.mk (embeddedManifolds n N)) (Over.mk q))

include hij hq hl

/-- Local families on the two parts of a disjoint union come from a family on the union. -/
theorem exists_familyClass_eq_of_disjointUnion {f : nerve (Over A) ⟶ X} {g : nerve (Over B) ⟶ X}
    (hf : f ≫ q = embeddedManifolds n A) (hg : g ≫ q = embeddedManifolds n B) :
    ∃ (m : nerve (Over M) ⟶ X) (hm : m ≫ q = embeddedManifolds n M),
      familyClass q (nerveMap (Over.map i) ≫ m) (comp_comp_eq hm _ rfl) = familyClass q f hf ∧
        familyClass q (nerveMap (Over.map j) ≫ m) (comp_comp_eq hm _ rfl) = familyClass q g hg := by
  obtain ⟨c, hci, hcj⟩ := exists_comp_eq_of_bijective (bijective_nerveMap_ballMap_app hij)
    (nerveMap (openBalls n A).ι ≫ f) (nerveMap (openBalls n B).ι ≫ g)
  have hc : c ≫ q = nerveMap (openBalls n M).ι ≫ embeddedManifolds n M :=
    hom_ext_of_bijective (bijective_nerveMap_ballMap_app hij)
      (by rw [← Category.assoc, hci, Category.assoc, hf]; rfl)
      (by rw [← Category.assoc, hcj, Category.assoc, hg]; rfl)
  obtain ⟨m, hm, e⟩ := exists_familyClass_comp_eq_of_isLocalAlong hq (hl M) c hc
  exact ⟨m, hm,
    familyClass_eq_of_isLocalAlong hq (hl A)
      ((familyClass_comp_eq e (nerveMap (ballMap i)) rfl).trans (familyClass_congr hci)),
    familyClass_eq_of_isLocalAlong hq (hl B)
      ((familyClass_comp_eq e (nerveMap (ballMap j)) rfl).trans (familyClass_congr hcj))⟩

/-- A local family on a disjoint union is determined by its restrictions to the two parts. -/
theorem familyClass_eq_of_disjointUnion {m m' : nerve (Over M) ⟶ X}
    {hm : m ≫ q = embeddedManifolds n M} {hm' : m' ≫ q = embeddedManifolds n M}
    (hi : familyClass q (nerveMap (Over.map i) ≫ m) (comp_comp_eq hm _ rfl) =
      familyClass q (nerveMap (Over.map i) ≫ m') (comp_comp_eq hm' _ rfl))
    (hj : familyClass q (nerveMap (Over.map j) ≫ m) (comp_comp_eq hm _ rfl) =
      familyClass q (nerveMap (Over.map j) ≫ m') (comp_comp_eq hm' _ rfl)) :
    familyClass q m hm = familyClass q m' hm' :=
  familyClass_eq_of_isLocalAlong hq (hl M) (familyClass_eq_of_bijective hq
    (bijective_nerveMap_ballMap_app hij) (familyClass_comp_eq hi (nerveMap (openBalls n A).ι) rfl)
      (familyClass_comp_eq hj (nerveMap (openBalls n B).ι) rfl))

end Families

section Framings

variable {n : ℕ} {D : SSet.{u+1}} {p : D ⟶ NFin.{u+1}} {π : D ⟶ MfldOp.{u} n}
  {A B M : Mfld.{u} n} {i : A ⟶ M} {j : B ⟶ M}

/-- A framed manifold is an object of the underlying ∞-category. -/
theorem vertex_mem_underlying (h : π ≫ MfldOp.proj n = p) {a : D _⦋0⦌}
    (ha : π.app _ a = MfldOp.pt A) : a ∈ (underlying p).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ => φ.app _ a) h).symm.trans
    ((congrArg ((MfldOp.proj n).app _) ha).trans ((congrArg (fun φ => φ.app (op ⦋0⦌)
      (nerveEquiv.symm A)) (MfldOp.ofNerve_comp_proj n)).trans (InfinityCat.const_app_vertex _ _))))

/-- The manifold `A` itself, among the manifolds embedded in it. -/
abbrev topVertex (A : Mfld.{u} n) : (nerve (Over A)) _⦋0⦌ :=
  nerveEquiv.symm (Over.mk (𝟙 A))

theorem isCofinal_topVertex (A : Mfld.{u} n) :
    IsCofinal (SSet.const (topVertex A) : (Δ[0] : SSet.{u + 1}) ⟶ nerve (Over A)) :=
  isCofinal_const_of_isTerminal Over.mkIdTerminal

/-- The manifold of a framed manifold, as the value of the diagram of embedded manifolds. -/
theorem forget_app_eq (h : π ≫ MfldOp.proj n = p) {a : D _⦋0⦌} (ha : π.app _ a = MfldOp.pt A) :
    (IsFramingTheory.forget n p π h).app _ ⟨a, vertex_mem_underlying h ha⟩ =
      (embeddedManifolds n A).app _ (topVertex A) :=
  Subtype.ext ha

section Edge

variable {a m : D _⦋0⦌} {e : Edge a m}
  (he : π.app _ e.edge = (MfldOp.ofNerve n).app _ (nerve.edgeMk i).edge)

include he

/-- The source of an edge over an embedding of `A` is a framing of `A`. -/
theorem app_source_eq : π.app _ a = MfldOp.pt A :=
  (e.map π).src_eq.symm.trans ((congrArg ((MfldOp n).δ 1) he).trans
    ((nerve.edgeMk i).map (MfldOp.ofNerve n)).src_eq)

/-- The target of an edge over an embedding in `M` is a framing of `M`. -/
theorem app_target_eq : π.app _ m = MfldOp.pt M :=
  (e.map π).tgt_eq.symm.trans ((congrArg ((MfldOp n).δ 0) he).trans
    ((nerve.edgeMk i).map (MfldOp.ofNerve n)).tgt_eq)

/-- An embedding of framed manifolds is a morphism of the underlying ∞-category. -/
theorem edge_mem_underlying (h : π ≫ MfldOp.proj n = p) :
    e.edge ∈ (underlying p).obj (op ⦋1⦌) := by
  have hs : SSet.yonedaEquiv.symm e.edge ≫ π =
      SSet.yonedaEquiv.symm (nerve.edgeMk i).edge ≫ MfldOp.ofNerve n :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, he])
  have hr : Subcomplex.range (SSet.yonedaEquiv.symm e.edge) ≤ underlying p :=
    range_le_fibre _ _ _ (by
      rw [← h, ← Category.assoc, hs, Category.assoc, MfldOp.ofNerve_comp_proj, comp_const])
  exact hr _ ⟨SSet.yonedaEquiv (𝟙 _), (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg _ (Category.id_comp _)).trans (Equiv.apply_symm_apply _ _))⟩

/-- An embedding of framed manifolds, as a morphism of the underlying ∞-category. -/
def underlyingEdge (h : π ≫ MfldOp.proj n = p) : Edge (X := (underlying p : SSet.{u + 1}))
    ⟨a, vertex_mem_underlying h (app_source_eq he)⟩
    ⟨m, vertex_mem_underlying h (app_target_eq he)⟩ :=
  Edge.mk ⟨e.edge, edge_mem_underlying he h⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)

end Edge

/-- An embedding, as a morphism of the category of manifolds embedded in its target. -/
def overEdge (i : A ⟶ M) : Edge (X := nerve (Over M)) (nerveEquiv.symm (Over.mk i))
    (nerveEquiv.symm (Over.mk (𝟙 M))) :=
  nerve.edgeMk (Over.homMk i)

theorem embeddedManifolds_app_overEdge (i : A ⟶ M) :
    ((embeddedManifolds n M).app (op ⦋1⦌) (overEdge i).edge).1 =
      (MfldOp.ofNerve n).app (op ⦋1⦌) (nerve.edgeMk i).edge :=
  congrArg ((MfldOp.ofNerve n).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- A point that is connected to the restriction to `A` of a family has an edge to its value on the
whole manifold. -/
theorem exists_edge_of_pointClass_restrict {X : SSet.{u + 1}}
    {q : X ⟶ (underlying (MfldOp.proj.{u} n) : SSet.{u + 1})} (hq : InfinityCat.IsRightFibration q)
    {m : nerve (Over M) ⟶ X} (hm : m ≫ q = embeddedManifolds n M) (i : A ⟶ M) {a : X _⦋0⦌}
    {ha : q.app _ a = (embeddedManifolds n A).app _ (topVertex A)}
    (h : pointClass q ((nerveMap (Over.map i) ≫ m).app _ (topVertex A))
      (app_app_eq (comp_comp_eq hm _ rfl) _) = pointClass q a ha) :
    ∃ e : Edge a (m.app _ (topVertex M)),
      q.app _ e.edge = (embeddedManifolds n M).app _ (overEdge i).edge := by
  have := hq.innerFibration
  obtain ⟨e, he⟩ := exists_edge_of_pointClass_eq hq h.symm
  exact exists_edge_comp_over q e ((overEdge i).map m)
    (Edge.CompStruct.idComp ((overEdge i).map (embeddedManifolds n M))) he
    (congrArg (fun φ => φ.app (op ⦋1⦌) (overEdge i).edge) hm)

/-- A point with an edge to the value of a family on the whole manifold is connected to the
restriction of the family. -/
theorem pointClass_restrict_eq {X : SSet.{u + 1}}
    {q : X ⟶ (underlying (MfldOp.proj.{u} n) : SSet.{u + 1})} (hq : InfinityCat.IsRightFibration q)
    {m : nerve (Over M) ⟶ X} (hm : m ≫ q = embeddedManifolds n M) (i : A ⟶ M) {a b : X _⦋0⦌}
    {ha : q.app _ a = (embeddedManifolds n A).app _ (topVertex A)}
    {hb : q.app _ b = (embeddedManifolds n M).app _ (topVertex M)} {e : Edge a b}
    (he : q.app _ e.edge = (embeddedManifolds n M).app _ (overEdge i).edge)
    (h : pointClass q (m.app _ (topVertex M)) (app_app_eq hm _) = pointClass q b hb) :
    pointClass q ((nerveMap (Over.map i) ≫ m).app _ (topVertex A))
      (app_app_eq (comp_comp_eq hm _ rfl) _) = pointClass q a ha :=
  pointClass_source_eq hq (w := (overEdge i).map (embeddedManifolds n M))
    (e := (overEdge i).map m) (congrArg (fun φ => φ.app (op ⦋1⦌) (overEdge i).edge) hm) he h

variable (hπ : IsFramingFunctor n p π) (hij : IsHomeomorph (Sum.elim i.1 j.1))

include hπ hij

/-- **Framings of two manifolds are restrictions of a framing of their disjoint union.** -/
theorem exists_framing {a b : D _⦋0⦌} (ha : π.app _ a = MfldOp.pt A)
    (hb : π.app _ b = MfldOp.pt B) : ∃ (m : D _⦋0⦌) (e : Edge a m) (e' : Edge b m),
      π.app _ m = MfldOp.pt M ∧
        π.app _ e.edge = (MfldOp.ofNerve n).app _ (nerve.edgeMk i).edge ∧
          π.app _ e'.edge = (MfldOp.ofNerve n).app _ (nerve.edgeMk j).edge := by
  obtain ⟨h, hr, hl⟩ := hπ
  obtain ⟨f, hf, ef⟩ := exists_pointClass_app_eq hr (isCofinal_topVertex A) (forget_app_eq h.1 ha)
  obtain ⟨g, hg, eg⟩ := exists_pointClass_app_eq hr (isCofinal_topVertex B) (forget_app_eq h.1 hb)
  obtain ⟨m, hm, mf, mg⟩ := exists_familyClass_eq_of_disjointUnion hij hr hl hf hg
  obtain ⟨e, he⟩ := exists_edge_of_pointClass_restrict hr hm i ((pointClass_app_eq mf _).trans ef)
  obtain ⟨e', he'⟩ := exists_edge_of_pointClass_restrict hr hm j ((pointClass_app_eq mg _).trans eg)
  exact ⟨_, e.map (underlying p).ι, e'.map (underlying p).ι,
    congrArg Subtype.val (app_app_eq hm (topVertex M)),
    (congrArg Subtype.val he).trans (embeddedManifolds_app_overEdge i),
    (congrArg Subtype.val he').trans (embeddedManifolds_app_overEdge j)⟩

/-- **A framing of a disjoint union is determined by its restrictions to the two parts**, up to a
path of framings. -/
theorem exists_edge_framing {a b m m' : D _⦋0⦌} {e : Edge a m} {e' : Edge a m'}
    {f : Edge b m} {f' : Edge b m'}
    (he : π.app _ e.edge = (MfldOp.ofNerve n).app _ (nerve.edgeMk i).edge)
    (he' : π.app _ e'.edge = (MfldOp.ofNerve n).app _ (nerve.edgeMk i).edge)
    (hf : π.app _ f.edge = (MfldOp.ofNerve n).app _ (nerve.edgeMk j).edge)
    (hf' : π.app _ f'.edge = (MfldOp.ofNerve n).app _ (nerve.edgeMk j).edge) :
    ∃ g : Edge m m', π.app _ g.edge = (MfldOp.{u} n).σ 0 (MfldOp.pt M) := by
  obtain ⟨h, hr, hl⟩ := hπ
  let q := IsFramingTheory.forget n p π h.1
  obtain ⟨F, hF, eF⟩ := exists_pointClass_app_eq hr (isCofinal_topVertex M)
    (forget_app_eq h.1 (app_target_eq he))
  obtain ⟨F', hF', eF'⟩ := exists_pointClass_app_eq hr (isCofinal_topVertex M)
    (forget_app_eq h.1 (app_target_eq he'))
  have key {A : Mfld.{u} n} {i : A ⟶ M} {a : D _⦋0⦌} {e : Edge a m} {e' : Edge a m'}
      (he : π.app _ e.edge = (MfldOp.ofNerve n).app _ (nerve.edgeMk i).edge)
      (he' : π.app _ e'.edge = (MfldOp.ofNerve n).app _ (nerve.edgeMk i).edge) :
      familyClass q (nerveMap (Over.map i) ≫ F) (comp_comp_eq hF _ rfl) =
        familyClass q (nerveMap (Over.map i) ≫ F') (comp_comp_eq hF' _ rfl) := by
    have ha := forget_app_eq h.1 (app_source_eq he)
    have h₁ := pointClass_restrict_eq hr hF i (ha := ha) (e := underlyingEdge he h.1)
      (Subtype.ext (he.trans (embeddedManifolds_app_overEdge i).symm)) eF
    have h₂ := pointClass_restrict_eq hr hF' i (ha := ha) (e := underlyingEdge he' h.1)
      (Subtype.ext (he'.trans (embeddedManifolds_app_overEdge i).symm)) eF'
    exact familyClass_eq_of_pointClass_eq hr (isCofinal_topVertex A) (h₁.trans h₂.symm)
  have hE : familyClass q F hF = familyClass q F' hF' :=
    familyClass_eq_of_disjointUnion hij hr hl (key he he') (key hf hf')
  obtain ⟨g, hg⟩ := exists_edge_of_pointClass_eq hr
    (eF.symm.trans ((pointClass_app_eq hE (topVertex M)).trans eF'))
  exact ⟨g.map (underlying p).ι, congrArg Subtype.val hg⟩

end Framings

end ComplementaryLemmas.DisjointUnion
