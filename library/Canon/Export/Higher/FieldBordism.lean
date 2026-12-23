/-
Bordisms with germs of fields along their cores.
-/
import Canon.AlgebraicTopology.SimplicialSet.Bisimplicial
import Canon.Geometry.Manifold.Bordism.Structured.Basic
import Canon.Lemmas.Export.Higher.OpenPart

/-!
# Bordisms with fields

A type of fields assigns a simplicial set to every family of `d`-manifolds and restricts along
fibrewise open embeddings.  A bordism with a `k`-simplex of fields is a bordism with the germ of
such a simplex along its core: a simplex of fields on an open neighbourhood of the core, up to
agreement on smaller neighbourhoods.  The germs along cores of cut-respecting embeddings that pull
the fields of the target back to those of the source make them a groupoid.  These groupoids form a
simplicial groupoid, and the diagonal of its nerve is the space of bordisms with fields.  Changes of
base, labels and multisimplices act on it.

## Main definitions

* `Export.FieldGerm D X c k`: the germs along a set `c` of the `k`-simplices of fields of a family.
* `Export.FieldsCorrespond D σ s t`: germs of fields at the two ends of a span have equal pullbacks.
* `Export.fieldBordismGroupoid S d D`: the simplicial groupoids of bordisms with fields in `D`.
* `Export.fieldBordismSpace S d D`: the simplicial presheaf of bordisms with fields in `D`.
-/

open CategoryTheory Limits Opposite Simplicial Set TopologicalSpace

noncomputable section

namespace Export

open Manifold Manifold.StructuredSite

variable {S : StructuredSite} {d : ℕ} {U U' : S.StCart} {l l' : ℕ} {m m' : Multisimplex d}
  {k k' k'' : SimplexCategoryᵒᵖ} {X Y Z : S.FEmb d}

/-- A presheaf of sets of fields is a simplicial presheaf of fields with constant values. -/
instance : Coe ((S.FEmb d)ᵒᵖ ⥤ Type) ((S.FEmb d)ᵒᵖ ⥤ SSet.{0}) :=
  ⟨fun D => D ⋙ Functor.const SimplexCategoryᵒᵖ⟩

/-! ### Open parts of families -/

/-- A map into the middle of an open embedding over one base is fibrewise an open embedding when
its composite is. -/
theorem isFiberwiseOpenEmbedding_of_comp {M V N L W : S.Obj} {p : M ⟶ V} {q : N ⟶ W} {r : L ⟶ W}
    {k : M ⟶ N} {f : N ⟶ L} {g : V ⟶ W} (hf : f ≫ r = q)
    (ho : IsStructuredOpenEmbedding S.reduction f)
    (h : S.IsFiberwiseOpenEmbedding p r (k ≫ f) g) : S.IsFiberwiseOpenEmbedding p q k g := by
  have := openEmbedding_mono ho
  refine ⟨by rw [← hf, ← Category.assoc, h.1], fun T t s hs => ?_⟩
  obtain ⟨P, a, b, ha, hat, has, huniv⟩ := h.2 t (s ≫ f) (by rw [Category.assoc, hf, hs])
  refine ⟨P, a, b, ha, hat, ?_, fun Z z w hzt hzs => huniv z w hzt ?_⟩
  · rw [← cancel_mono f, Category.assoc, has, Category.assoc]
  · rw [← Category.assoc, hzs, Category.assoc]

/-- The domain of an open embedding into the total space of a family, as a family over the same
base. -/
abbrev openFamily (X : S.FEmb d) {K : S.Obj} {j : K ⟶ X.total}
    (hj : IsStructuredOpenEmbedding S.reduction j) : S.FEmb d where
  total := K
  base := X.base
  proj := j ≫ X.proj
  isSubmersion := isSubmersion_openEmbedding_comp X.isSubmersion hj
  cartesian_base := X.cartesian_base

/-- The inclusion of an open part of a family. -/
def openFamilyIncl (X : S.FEmb d) {K : S.Obj} {j : K ⟶ X.total}
    (hj : IsStructuredOpenEmbedding S.reduction j) : openFamily X hj ⟶ X where
  total := j
  base := 𝟙 X.base
  isFiberwiseOpenEmbedding := isFiberwiseOpenEmbedding_of_openEmbedding rfl hj

/-- The part of a family over an open set of its total space, as a family over the same base. -/
abbrev openPart (X : S.FEmb d) (O : Opens X.Tot) : S.FEmb d :=
  openFamily X (openEmbedding_openIncl X.total O)

/-- The restriction of a morphism of families to open parts. -/
def openPartMap (a : X ⟶ Y) {O : Opens X.Tot} {P : Opens Y.Tot}
    (h : ∀ x ∈ O, S.reduction.map a.total x ∈ P) : openPart X O ⟶ openPart Y P where
  total := openLift (openEmbedding_openIncl Y.total P) (openIncl X.total O ≫ a.total) fun w => by
    rw [range_openIncl, map_comp_apply]
    exact h _ ((range_openIncl X.total O).subset ⟨w, rfl⟩)
  base := a.base
  isFiberwiseOpenEmbedding := by
    refine isFiberwiseOpenEmbedding_of_comp (f := openIncl Y.total P) (r := Y.proj) rfl
      (openEmbedding_openIncl Y.total P) ?_
    rw [openLift_comp]
    have := (openFamilyIncl X (openEmbedding_openIncl X.total O) ≫ a).isFiberwiseOpenEmbedding
    rwa [FEmb.comp_base, openFamilyIncl, Category.id_comp] at this

/-- Restrictions to open parts compose. -/
theorem openPartMap_comp (a : X ⟶ Y) (b : Y ⟶ Z) {O : Opens X.Tot} {P : Opens Y.Tot}
    {Q : Opens Z.Tot} (h : ∀ x ∈ O, S.reduction.map a.total x ∈ P)
    (h' : ∀ x ∈ P, S.reduction.map b.total x ∈ Q) :
    openPartMap a h ≫ openPartMap b h' = openPartMap (a ≫ b) (P := Q) fun x hx => by
      rw [FEmb.comp_total, map_comp_apply]; exact h' _ (h x hx) := by
  refine FEmb.hom_ext ?_ rfl
  have := openEmbedding_mono (openEmbedding_openIncl Z.total Q)
  rw [← cancel_mono (openIncl Z.total Q)]
  simp [openPartMap]

/-- The restriction of a family over an open set to a smaller open set. -/
def openPartRes {O P : Opens X.Tot} (h : O ≤ P) : openPart X O ⟶ openPart X P :=
  openPartMap (𝟙 X) fun x hx => (congrArg (· ∈ P) (map_id_apply x)).mpr (h hx)

/-- Restrictions to smaller open sets compose. -/
theorem openPartRes_comp {O P Q : Opens X.Tot} (h : O ≤ P) (h' : P ≤ Q) :
    openPartRes h ≫ openPartRes h' = openPartRes (h.trans h') := by
  simp only [openPartRes, openPartMap_comp, Category.comp_id]

/-- The preimage of an open set under a morphism of families. -/
def openPreimage (a : X ⟶ Y) (P : Opens Y.Tot) : Opens X.Tot :=
  ⟨S.reduction.map a.total ⁻¹' P, P.isOpen.preimage (S.reduction.map a.total).contMDiff.continuous⟩

/-- The restriction of a morphism of families to an open set of the target and its preimage. -/
def openPartPull (a : X ⟶ Y) (P : Opens Y.Tot) : openPart X (openPreimage a P) ⟶ openPart Y P :=
  openPartMap a fun _ hx => hx

/-- Restriction to a smaller open set commutes with morphisms of families. -/
theorem openPartRes_pull (a : X ⟶ Y) {O P : Opens Y.Tot} (h : O ≤ P) :
    openPartRes (fun _ hx => h hx : openPreimage a O ≤ openPreimage a P) ≫ openPartPull a P =
      openPartPull a O ≫ openPartRes h :=
  (openPartMap_comp _ _ _ _).trans (Eq.trans (by simp only [Category.id_comp, Category.comp_id])
    (openPartMap_comp _ _ _ _).symm)

/-! ### Germs of fields -/

variable {D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}} {c : Set X.Tot} {c' : Set Y.Tot} {c'' : Set Z.Tot}

/-- Successive pullbacks of a field. -/
theorem field_map_map (f : X ⟶ Y) (g : Y ⟶ Z) (s : (D.obj (op Z)).obj k) :
    (D.map f.op).app k ((D.map g.op).app k s) = (D.map (f ≫ g).op).app k s := by
  rw [op_comp, D.map_comp]
  rfl

/-- A `k`-simplex of fields on some open neighbourhood of a set `c` of points of a family. -/
abbrev NearField (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) (X : S.FEmb d) (c : Set X.Tot)
    (k : SimplexCategoryᵒᵖ) : Type :=
  Σ O : {O : Opens X.Tot // c ⊆ O}, (D.obj (op (openPart X O.1))).obj k

/-- Two simplices of fields near a set of points agree there when they have the same restriction to
some smaller open neighbourhood. -/
def nearFieldSetoid (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) (X : S.FEmb d) (c : Set X.Tot)
    (k : SimplexCategoryᵒᵖ) : Setoid (NearField D X c k) where
  r s t := ∃ (O : Opens X.Tot) (_ : c ⊆ O) (h : O ≤ s.1.1) (h' : O ≤ t.1.1),
    (D.map (openPartRes h).op).app k s.2 = (D.map (openPartRes h').op).app k t.2
  iseqv :=
    { refl := fun s => ⟨s.1.1, s.1.2, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨O, hc, h, h', e⟩ => ⟨O, hc, h', h, e.symm⟩
      trans := fun {s t u} ⟨O, hc, h, h', e⟩ ⟨O', hc', i, i', e'⟩ =>
        ⟨O ⊓ O', subset_inter hc hc', inf_le_left.trans h, inf_le_right.trans i', by
          have e₁ := congrArg ((D.map (openPartRes (inf_le_left : O ⊓ O' ≤ O)).op).app k) e
          have e₂ := congrArg ((D.map (openPartRes (inf_le_right : O ⊓ O' ≤ O')).op).app k) e'
          rw [field_map_map, field_map_map, openPartRes_comp, openPartRes_comp] at e₁ e₂
          exact e₁.trans e₂⟩ }

/-- The **germs of fields** along a set `c` of points of a family, in simplicial degree `k`, for a
simplicial presheaf `D` of fields.  When `c` is the core of a bordism this is the restriction of the
fields to the germ of the core.

See more: grady-pavlov-geometric-cobordism-hypothesis p.16
Convention: a germ is a class of simplices of fields on the open neighbourhoods of `c` in the total space, each taken as a family over the same base; two are identified when they agree on a smaller neighbourhood. -/
def FieldGerm (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) (X : S.FEmb d) (c : Set X.Tot)
    (k : SimplexCategoryᵒᵖ) : Type :=
  Quotient (nearFieldSetoid D X c k)

/-- The pullback of a simplex of fields near a set of points along a morphism of families that
carries another set of points into it, with a simplicial operator applied. -/
def NearField.pullback (a : X ⟶ Y) (h : ∀ x ∈ c, S.reduction.map a.total x ∈ c') (θ : k ⟶ k')
    (s : NearField D Y c' k) : NearField D X c k' :=
  ⟨⟨openPreimage a s.1.1, fun x hx => s.1.2 (h x hx)⟩,
    (D.map (openPartPull a s.1.1).op).app k' ((D.obj _).map θ s.2)⟩

/-- The **pullback of a germ of fields** along a morphism of families that carries the set `c` of
points into `c'`, with a simplicial operator `θ` applied.

See more: grady-pavlov-geometric-cobordism-hypothesis p.16 -/
def FieldGerm.pullback (a : X ⟶ Y) (h : ∀ x ∈ c, S.reduction.map a.total x ∈ c') (θ : k ⟶ k') :
    FieldGerm D Y c' k → FieldGerm D X c k' :=
  Quotient.map' (s₁ := nearFieldSetoid D Y c' k) (s₂ := nearFieldSetoid D X c k')
    (NearField.pullback a h θ) fun s t ⟨O, hc, i, i', e⟩ => by
      have key : ∀ {P : Opens Y.Tot} (hP : O ≤ P) (v : (D.obj (op (openPart Y P))).obj k),
          (D.map (openPartRes (fun _ hx => hP hx : openPreimage a O ≤ openPreimage a P)).op).app k'
            ((D.map (openPartPull a P).op).app k' ((D.obj _).map θ v)) =
          (D.map (openPartPull a O).op).app k'
            ((D.obj _).map θ ((D.map (openPartRes hP).op).app k v)) := fun hP v => by
        rw [← NatTrans.naturality_apply, field_map_map, field_map_map, openPartRes_pull]
      exact ⟨openPreimage a O, fun x hx => hc (h x hx), fun _ hx => i hx, fun _ hx => i' hx,
        (key i s.2).trans ((congrArg (fun v => (D.map (openPartPull a O).op).app k'
          ((D.obj _).map θ v)) e).trans (key i' t.2).symm)⟩

/-- Pullbacks along equal morphisms with equal operators are equal. -/
theorem FieldGerm.pullback_congr {a a' : X ⟶ Y} (ha : a = a') {θ θ' : k ⟶ k'} (hθ : θ = θ')
    (h : ∀ x ∈ c, S.reduction.map a.total x ∈ c') (h' : ∀ x ∈ c, S.reduction.map a'.total x ∈ c')
    (s : FieldGerm D Y c' k) : s.pullback a h θ = s.pullback a' h' θ' := by
  subst ha hθ
  rfl

/-- Pullback along an identity does nothing. -/
theorem FieldGerm.pullback_id (h : ∀ x ∈ c, S.reduction.map (𝟙 X : X ⟶ X).total x ∈ c)
    (s : FieldGerm D X c k) : s.pullback (𝟙 X) h (𝟙 k) = s := by
  induction s using Quotient.ind with | _ s => ?_
  have hO : s.1.1 ≤ openPreimage (𝟙 X) s.1.1 := fun x hx =>
    (congrArg (· ∈ s.1.1) (map_id_apply x)).mpr hx
  refine Quotient.sound (s := nearFieldSetoid D X c k) ⟨s.1.1, s.1.2, hO, le_rfl, ?_⟩
  refine (congrArg (fun v => (D.map (openPartRes hO).op).app k
    ((D.map (openPartPull (𝟙 X) s.1.1).op).app k v)) ((D.obj _).map_id_apply _ s.2)).trans
      ((field_map_map _ _ _).trans ?_)
  exact congrArg (fun f => (D.map (Quiver.Hom.op f)).app k s.2)
    ((openPartMap_comp _ _ _ _).trans (by simp only [Category.comp_id]; rfl))

/-- Successive pullbacks of a germ. -/
theorem FieldGerm.pullback_pullback (a : X ⟶ Y) (b : Y ⟶ Z)
    (h : ∀ x ∈ c, S.reduction.map a.total x ∈ c') (h' : ∀ y ∈ c', S.reduction.map b.total y ∈ c'')
    (θ : k ⟶ k') (θ' : k' ⟶ k'') (s : FieldGerm D Z c'' k) :
    (s.pullback b h' θ).pullback a h θ' = s.pullback (a ≫ b)
      (fun x hx => by rw [FEmb.comp_total, map_comp_apply]; exact h' _ (h x hx)) (θ ≫ θ') := by
  induction s using Quotient.ind with | _ s => ?_
  have hO : openPreimage a (openPreimage b s.1.1) ≤ openPreimage (a ≫ b) s.1.1 := fun x hx =>
    (congrArg (· ∈ s.1.1) (map_comp_apply a.total b.total x)).mpr hx
  refine Quotient.sound (s := nearFieldSetoid D X c k'')
    ⟨openPreimage a (openPreimage b s.1.1), fun x hx => s.1.2 (h' _ (h x hx)), le_rfl, hO, ?_⟩
  let v := (D.obj (op (openPart Z s.1.1))).map (θ ≫ θ') s.2
  have e : (D.obj _).map θ' ((D.map (openPartPull b s.1.1).op).app k' ((D.obj _).map θ s.2)) =
      (D.map (openPartPull b s.1.1).op).app k'' v := by
    rw [← NatTrans.naturality_apply, ← Functor.map_comp_apply]
  refine (congrArg (fun v => (D.map (openPartRes le_rfl).op).app k''
    ((D.map (openPartPull a _).op).app k'' v)) e).trans ?_
  refine (congrArg ((D.map (openPartRes le_rfl).op).app k'') (field_map_map _ _ _)).trans
    ((field_map_map _ _ _).trans ((congrArg (fun f => (D.map (Quiver.Hom.op f)).app k'' v) ?_).trans
      (field_map_map _ _ _).symm))
  exact (congrArg (CategoryStruct.comp (openPartRes le_rfl)) (openPartMap_comp a b _ _)).trans
    ((openPartMap_comp (𝟙 X) (a ≫ b) _ _).trans (openPartMap_comp (𝟙 X) (a ≫ b) _ _).symm)

/-! ### Correspondence under a span -/

variable {A B C : Bordism S U l m}

/-- The middle of a span of bordisms, as a family. -/
abbrev spanFamily (σ : Bordism.Span A B) : S.FEmb d :=
  openFamily A.family σ.openEmbedding_left

/-- The left leg of a span of bordisms, as a morphism of families. -/
abbrev spanLeft (σ : Bordism.Span A B) : spanFamily σ ⟶ A.family :=
  openFamilyIncl A.family σ.openEmbedding_left

/-- The right leg of a span of bordisms, as a morphism of families. -/
def spanRight (σ : Bordism.Span A B) : spanFamily σ ⟶ B.family where
  total := σ.right
  base := 𝟙 U.obj
  isFiberwiseOpenEmbedding :=
    isFiberwiseOpenEmbedding_of_openEmbedding σ.over_base.symm σ.openEmbedding_right

/-- For a simplicial presheaf `D` of fields, the germs `s` and `t` of simplices of fields along the
cores of two bordisms **correspond** under a span of cut-respecting embeddings: their pullbacks
along the two legs to the middle of the span are equal germs along the core.  So `s` is the
structure pulled back from `t` by the diffeomorphism of the span.

See more: grady-pavlov-geometric-cobordism-hypothesis p.16
Convention: the germ of a diffeomorphism is given by a span, so the two germs of fields are compared in its middle, an open part of both families that contains the cores. -/
def FieldsCorrespond (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) (σ : Bordism.Span A B)
    (s : FieldGerm D A.family A.core k) (t : FieldGerm D B.family B.core k) : Prop :=
  s.pullback (c := S.reduction.map σ.left ⁻¹' A.core) (spanLeft σ) (fun _ hx => hx) (𝟙 k) =
    t.pullback (spanRight σ) (fun x hx => (σ.mem_core_iff x).1 hx) (𝟙 k)

variable {s : FieldGerm D A.family A.core k} {t : FieldGerm D B.family B.core k}
  {u : FieldGerm D C.family C.core k}

/-- Germs of fields that correspond under a span have equal pullbacks to every family that maps
into the middle of the span. -/
theorem FieldsCorrespond.pullback_eq {σ : Bordism.Span A B} (h : FieldsCorrespond D σ s t)
    (a : X ⟶ A.family) (b : X ⟶ B.family) (j : X.total ⟶ σ.obj) (ha : a.total = j ≫ σ.left)
    (hb : b.total = j ≫ σ.right) (hab : a.base = b.base)
    (hc : ∀ x ∈ c, S.reduction.map a.total x ∈ A.core)
    (hc' : ∀ x ∈ c, S.reduction.map b.total x ∈ B.core) (θ : k ⟶ k') :
    s.pullback a hc θ = t.pullback b hc' θ := by
  let e : X ⟶ spanFamily σ :=
    { total := j
      base := a.base
      isFiberwiseOpenEmbedding := isFiberwiseOpenEmbedding_of_comp (f := σ.left) (r := prod.snd)
        rfl σ.openEmbedding_left (ha ▸ a.isFiberwiseOpenEmbedding) }
  have he : ∀ x ∈ c, S.reduction.map e.total x ∈ S.reduction.map σ.left ⁻¹' A.core := by
    intro x hx
    have := hc x hx
    rwa [ha, map_comp_apply] at this
  refine (FieldGerm.pullback_congr (FEmb.hom_ext ha (Category.comp_id _).symm)
    (Category.id_comp θ).symm _ _ s).trans ((FieldGerm.pullback_pullback e (spanLeft σ) he
      (fun _ hx => hx) _ _ s).symm.trans ((congrArg (fun v => v.pullback e he θ) h).trans
        ((FieldGerm.pullback_pullback e (spanRight σ) he _ _ _ t).trans
          (FieldGerm.pullback_congr ?_ (Category.id_comp θ) _ _ t))))
  exact FEmb.hom_ext hb.symm ((Category.comp_id _).trans hab)

/-- A germ of fields corresponds to itself under the identity span. -/
theorem fieldsCorrespond_refl (s : FieldGerm D A.family A.core k) :
    FieldsCorrespond D (Bordism.Span.refl A) s s :=
  rfl

/-- Correspondence of germs of fields is symmetric. -/
theorem FieldsCorrespond.symm {σ : Bordism.Span A B} (h : FieldsCorrespond D σ s t) :
    FieldsCorrespond D σ.symm t s :=
  (h.pullback_eq (spanRight σ.symm) (spanLeft σ.symm) (𝟙 σ.obj) (Category.id_comp _).symm
    (Category.id_comp _).symm rfl _ (fun _ hx => hx) (𝟙 k)).symm

/-- Correspondence of germs of fields composes. -/
theorem FieldsCorrespond.comp {σ : Bordism.Span A B} {τ : Bordism.Span B C}
    (h : FieldsCorrespond D σ s t) (h' : FieldsCorrespond D τ t u) :
    FieldsCorrespond D (σ.comp τ) s u := by
  let b : spanFamily (σ.comp τ) ⟶ B.family :=
    { total := σ.middleFst τ ≫ σ.right
      base := 𝟙 U.obj
      isFiberwiseOpenEmbedding := isFiberwiseOpenEmbedding_of_openEmbedding
        (by rw [Category.assoc, ← σ.over_base, ← Category.assoc])
        (openEmbedding_comp (openEmbedding_of_isPullback (σ.isPullback_middle τ)
          τ.openEmbedding_left) σ.openEmbedding_right) }
  have hb : ∀ x ∈ S.reduction.map (σ.comp τ).left ⁻¹' A.core,
      S.reduction.map b.total x ∈ B.core := fun x hx => by
    rw [map_comp_apply]
    refine (σ.mem_core_iff _).1 ?_
    rw [← map_comp_apply]
    exact hx
  exact (h.pullback_eq (spanLeft (σ.comp τ)) b (σ.middleFst τ) rfl rfl rfl _ hb (𝟙 k)).trans
    (h'.pullback_eq b (spanRight (σ.comp τ)) (σ.middleSnd τ) (σ.isPullback_middle τ).w.symm rfl rfl
      hb _ (𝟙 k))

/-- Corresponding germs of fields stay so under changes of base and simplicial operators. -/
theorem FieldsCorrespond.transform {σ : Bordism.Span A B} (h : FieldsCorrespond D σ s t)
    (θ : k ⟶ k') (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m) :
    FieldsCorrespond D (σ.transform g F f)
      (s.pullback (FEmb.trivialBaseChange A.manifold A.dim_eq g)
        (fun _ hx => Bordism.core_transform g F f A hx) θ)
      (t.pullback (FEmb.trivialBaseChange B.manifold B.dim_eq g)
        (fun _ hx => Bordism.core_transform g F f B hx) θ) :=
  (FieldGerm.pullback_pullback _ _ _ _ _ _ s).trans ((h.pullback_eq _ _ (σ.baseMap g)
    (σ.isPullback_base g).w.symm (σ.baseRight_totalMap g) rfl _ _ _).trans
      (FieldGerm.pullback_pullback _ _ _ _ _ _ t).symm)

/-! ### The simplicial groupoids -/

/-- A bordism with the germ of a simplex of fields along its core, as a pair. -/
def FieldBordismObj (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0})
    (x : BordismIndex S d × SimplexCategoryᵒᵖ) : Type :=
  Σ A : Bordism S x.1.1.1.unop x.1.1.2 x.1.2.unop, FieldGerm D A.family A.core x.2

variable {x y z : BordismIndex S d × SimplexCategoryᵒᵖ}

/-- A morphism of bordisms with fields: a germ some representative of which makes the fields
correspond. -/
def FieldBordismHom (P Q : FieldBordismObj D x) : Type :=
  { φ : P.1 ⟶ Q.1 // ∃ σ, Bordism.Germ.mk σ = φ ∧ FieldsCorrespond D σ P.2 Q.2 }

instance : Groupoid (FieldBordismObj D x) where
  Hom := FieldBordismHom
  id P := ⟨𝟙 P.1, _, rfl, fieldsCorrespond_refl P.2⟩
  comp φ ψ := ⟨φ.1 ≫ ψ.1, let ⟨σ, hσ, h⟩ := φ.2; let ⟨τ, hτ, h'⟩ := ψ.2
    ⟨σ.comp τ, hσ ▸ hτ ▸ rfl, h.comp h'⟩⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)
  inv φ := ⟨Groupoid.inv φ.1, let ⟨σ, hσ, h⟩ := φ.2; ⟨σ.symm, hσ ▸ rfl, h.symm⟩⟩
  inv_comp _ := Subtype.ext (Groupoid.inv_comp _)
  comp_inv _ := Subtype.ext (Groupoid.comp_inv _)

/-- Equal bordisms have one core. -/
theorem mem_core_of_eq {A B : Bordism S U l m} (h : A = B) (x : B.family.Tot) (hx : x ∈ B.core) :
    S.reduction.map (eqToHom (congrArg Bordism.family h.symm)).total x ∈ A.core := by
  subst h
  exact (congrArg (· ∈ A.core) (map_id_apply x)).mpr hx

/-- Germs of fields on equal bordisms are equal when they correspond along the equality. -/
theorem FieldBordismObj.heq_ext {P Q : FieldBordismObj D x} (h : P.1 = Q.1)
    (h' : P.2.pullback (eqToHom (congrArg Bordism.family h.symm)) (mem_core_of_eq h) (𝟙 x.2) =
      Q.2) : P = Q := by
  obtain ⟨A, s⟩ := P
  obtain ⟨B, t⟩ := Q
  change A = B at h
  subst h
  exact congrArg (Sigma.mk A) ((FieldGerm.pullback_id _ s).symm.trans h')

/-- Germs of bordisms with fields are equal when the germs of bordisms are. -/
theorem FieldBordismHom.heq_ext {P P' Q Q' : FieldBordismObj D x} (hP : P = P')
    (hQ : Q = Q') {φ : P ⟶ Q} {ψ : P' ⟶ Q'} (h : HEq φ.1 ψ.1) : HEq φ ψ := by
  subst hP; subst hQ
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

variable (D) in
/-- Bordisms with fields carried along a change of base, labels and multisimplices and a simplicial
operator on the fields. -/
def fieldTransform (φ : x ⟶ y) : FieldBordismObj D x ⥤ FieldBordismObj D y where
  obj P := ⟨P.1.transform φ.1.1.1.unop φ.1.1.2 φ.1.2.unop,
    P.2.pullback (FEmb.trivialBaseChange P.1.manifold P.1.dim_eq φ.1.1.1.unop)
      (fun _ hx => Bordism.core_transform φ.1.1.1.unop φ.1.1.2 φ.1.2.unop P.1 hx) φ.2⟩
  map ψ := ⟨(Bordism.transformFunctor φ.1.1.1.unop φ.1.1.2 φ.1.2.unop).map ψ.1,
    let ⟨σ, hσ, h⟩ := ψ.2
    ⟨σ.transform φ.1.1.1.unop φ.1.1.2 φ.1.2.unop, hσ ▸ rfl,
      h.transform φ.2 φ.1.1.1.unop φ.1.1.2 φ.1.2.unop⟩⟩
  map_id P := Subtype.ext ((Bordism.transformFunctor _ _ _).map_id P.1)
  map_comp ψ χ := Subtype.ext ((Bordism.transformFunctor _ _ _).map_comp ψ.1 χ.1)

/-- The changes by identities give the identity functor on bordisms with fields. -/
theorem fieldTransform_id (x : BordismIndex S d × SimplexCategoryᵒᵖ) :
    fieldTransform D (𝟙 x) = 𝟭 _ := by
  have hobj : ∀ P : FieldBordismObj D x, (fieldTransform D (𝟙 x)).obj P = P := by
    rintro ⟨A, s⟩
    refine FieldBordismObj.heq_ext (Bordism.transform_id A)
      ((FieldGerm.pullback_pullback _ _ _ _ _ _ s).trans ?_)
    refine (FieldGerm.pullback_congr (a' := 𝟙 A.family) ?_ (Category.comp_id (𝟙 x.2)) _
      (fun x hx => (congrArg (· ∈ A.core) (map_id_apply x)).mpr hx) s).trans
        (FieldGerm.pullback_id _ s)
    exact (Category.id_comp _).trans (FEmb.hom_ext prod.map_id_id rfl)
  exact Functor.hext hobj fun P Q φ => FieldBordismHom.heq_ext (hobj P) (hobj Q)
    (Functor.hcongr_hom (Bordism.transformFunctor_id _ _ _) φ.1)

/-- Successive changes of bordisms with fields compose. -/
theorem fieldTransform_comp (φ : x ⟶ y) (ψ : y ⟶ z) :
    fieldTransform D (φ ≫ ψ) = fieldTransform D φ ⋙ fieldTransform D ψ := by
  have hobj : ∀ P : FieldBordismObj D x, (fieldTransform D (φ ≫ ψ)).obj P =
      (fieldTransform D φ ⋙ fieldTransform D ψ).obj P := by
    rintro ⟨A, s⟩
    refine FieldBordismObj.heq_ext (Bordism.transform_comp φ.1.1.1.unop ψ.1.1.1.unop φ.1.1.2
      ψ.1.1.2 φ.1.2.unop ψ.1.2.unop A) ?_
    refine (FieldGerm.pullback_pullback _ _ _ _ _ _ s).trans ((FieldGerm.pullback_congr ?_
      (Category.comp_id _) _ _ s).trans (FieldGerm.pullback_pullback _ _ _ _ _ _ s).symm)
    exact (Category.id_comp _).trans (FEmb.hom_ext (prod.map_id_comp _ _) rfl)
  exact Functor.hext hobj fun P Q χ => FieldBordismHom.heq_ext (hobj P) (hobj Q)
    (Functor.hcongr_hom (Bordism.transformFunctor_comp φ.1.1.1.unop ψ.1.1.1.unop φ.1.1.2 ψ.1.1.2
      φ.1.2.unop ψ.1.2.unop) χ.1)

variable (S d) in
/-- The **simplicial groupoids of `d`-uple bordisms with fields in `D`**, as a functor on cartesian
bases, finite pointed sets, `d`-fold multisimplices and simplicial degrees, for a type of fields
`D`: a simplicial presheaf on families of `d`-manifolds and fibrewise open embeddings.  At
`(U, ⟨l⟩, m)` and in degree `k` the objects are the `d`-fold bordisms with the germ of a `k`-simplex
of fields along the core.  The morphisms are the germs along cores of cut-respecting diffeomorphisms
that pull the germ of fields of the target back to that of the source.  A map of bases pulls cuts,
labels and fields back, a pointed map is composed with the labelling, and a map of multisimplices
removes or repeats cuts; the fields are restricted to the germ of the new core.

See more: grady-pavlov-geometric-cobordism-hypothesis p.16 -/
def fieldBordismGroupoid (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) :
    BordismIndex S d × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} where
  obj x := Cat.of (FieldBordismObj D x)
  map φ := (fieldTransform D φ).toCatHom
  map_id x := Cat.Hom.ext (fieldTransform_id x)
  map_comp φ ψ := Cat.Hom.ext (fieldTransform_comp φ ψ)

variable (S d) in
/-- The **`d`-uple bordisms with fields in `D`**, as a simplicial presheaf on cartesian bases,
finite pointed sets and `d`-fold multisimplices, for a simplicial presheaf `D` of fields: the
diagonal of the nerve of the simplicial groupoids of bordisms with fields.

See more: grady-pavlov-geometric-cobordism-hypothesis p.16 -/
def fieldBordismSpace (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) :
    ((ObjectProperty.FullSubcategory S.cartesian)ᵒᵖ × FinPointed) × (Multisimplex d)ᵒᵖ ⥤ SSet.{0} :=
  Functor.curry.obj (fieldBordismGroupoid S d D ⋙ nerveFunctor) ⋙ Functor.uncurry ⋙ BisSet.diagonal

end Export

end
