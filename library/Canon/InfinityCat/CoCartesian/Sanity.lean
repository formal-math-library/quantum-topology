import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.FullSubcomplex.Sanity
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Tests for coCartesian edges, coCartesian fibrations and associated functors

* CoCartesian edges: every edge is coCartesian for an isomorphism and for a Kan fibration; for
  the nerve of a functor between categories the coCartesian edges are the coCartesian morphisms
  of ordinary category theory, and over the one-object category they are the isomorphisms; an
  edge of a simplicial subset need not be coCartesian for the inclusion; for finite families of
  truth values the coCartesian edges are those whose target consists of the disjunctions of the
  members of the source.
* The filling condition is needed in every dimension: the edge from `0` to `1` of a horn is not
  coCartesian for the inclusion of the horn in its simplex.
* CoCartesian fibrations: isomorphisms; the inclusion of a full simplicial subset is one
  exactly when the subset contains the target of every edge that starts in it; nerves of
  categories of elements and the nerve of finite families of truth values; not the map from
  `Λ[2, 1]` to a point, whose edges lift but which is not an inner fibration.
* Associated functors: for an identity map every map between the fibres, which are points, is
  associated to every edge; the maps induced on categories of elements and the disjunction of
  truth values are associated to the edges that induce them.
* Further tests: the universal property of a coCartesian edge in dimension `2`; for the map of
  nerves induced by a monotone map of preorders, criteria for an edge to be coCartesian and
  for the map to be a coCartesian fibration (the successor map of `ℕ` is one, the inclusion of
  `Fin n` into `ℕ` is not); on vertices, the functor associated to a morphism `f` for a
  category of elements is `F.map f`; for finite families of truth values the functor
  associated to an edge is unique, and taking the first member of a pair is not associated
  to the edge whose associated functor takes the disjunction.
* Uniqueness, further: for a category of elements, every functor associated to the edge of `f`
  is `F.map f` on vertices, and two functors associated to the same edge are equal; for finite
  families of truth values every functor associated to the edge of a pointed map takes the
  disjunctions over the fibres of that map, and the identity is not associated to the edge of
  the map to the base point.
* Base change and the base `Δ[1]`: an edge of a pullback whose image is coCartesian is
  coCartesian for the pulled-back map, and likewise for coCartesian transformations; over
  `Δ[1]` and its non-degenerate edge, being an associated functor is the condition of the
  source; a functor associated to an edge `f` of a general base gives a functor associated,
  in the sense of the source, for the pullback along `f`.
* Monotone maps of preorders, further: a functor associated to the edge `a ≤ b` sends a vertex
  `x` over `a` below every `z ≥ x` whose image is above `b`.
* Composition and base change: a `p`-coCartesian edge whose image is `q`-coCartesian is
  coCartesian for the composite of `p` and `q`; the composite of two coCartesian fibrations is
  a coCartesian fibration; a pullback of a coCartesian fibration is a coCartesian fibration.
-/

namespace InfinityCat.CoCartesianSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe v u

variable {X S : SSet.{u}}

/-- A coCartesian fibration is an inner fibration. -/
theorem innerFibration_of_isCoCartesianFibration {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) : InnerFibration p :=
  hp.1

/-! ### CoCartesian edges -/

/-- Every edge is coCartesian for an isomorphism of simplicial sets. -/
theorem isCoCartesianEdge_of_isIso (p : X ⟶ S) [IsIso p] (e : X _⦋1⦌) :
    IsCoCartesianEdge p e := by
  intro n σ₀ τ h _
  refine ⟨τ ≫ inv p, ?_, by simp⟩
  rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

open HomotopicalAlgebra modelCategoryQuillen in
/-- Every edge is coCartesian for a Kan fibration, where a horn may have many fillers. -/
theorem isCoCartesianEdge_of_fibration (p : X ⟶ S) [Fibration p] (e : X _⦋1⦌) :
    IsCoCartesianEdge p e := by
  intro n σ₀ τ h _
  have sq : CommSq σ₀ Λ[n + 2, 0].ι p τ := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- For the nerve of a functor `P : E ⥤ B` between categories, the edge of a morphism `f` is
coCartesian exactly when `f` is a coCartesian morphism in the sense of ordinary category
theory: every morphism `g` out of the source of `f` whose image factors as `P f ≫ w` factors
uniquely as `f ≫ h` with `P h = w`. -/
theorem isCoCartesianEdge_nerveMap_iff {E B : Type u} [Category.{v} E] [Category.{v} B]
    (P : E ⥤ B) {x y : E} (f : x ⟶ y) :
    IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) ↔
      ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f ≫ w = P.map g →
        ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g :=
  isCoCartesianEdge_nerveMap_mk₁_iff P f

/-- For the nerve of a functor the coCartesian edges are Mathlib's strongly coCartesian
morphisms. -/
theorem isCoCartesianEdge_nerveMap_iff_isStronglyCocartesian {E B : Type u} [Category.{v} E]
    [Category.{v} B] (P : E ⥤ B) {x y : E} (f : x ⟶ y) :
    IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) ↔
      P.IsStronglyCocartesian (P.map f) f := by
  have lift {a b : E} (w : P.obj a ⟶ P.obj b) (h : a ⟶ b) : P.IsHomLift w h ↔ P.map h = w :=
    ⟨fun _ => (IsHomLift.eq_of_isHomLift P w h).symm, fun e => e ▸ inferInstance⟩
  rw [isCoCartesianEdge_nerveMap_iff]
  refine ⟨fun H => ⟨fun w g _ => ?_⟩, fun H z g w hw => ?_⟩
  · simpa only [lift] using H g w (IsHomLift.eq_of_isHomLift P _ g)
  · have : P.IsHomLift (P.map f ≫ w) g := (lift _ _).2 hw.symm
    simpa only [lift] using H.universal_property' w g

/-- For the map from the nerve of a category to the nerve of the category with one object and
one morphism, the coCartesian edges are the edges of the isomorphisms. -/
theorem isCoCartesianEdge_nerveMap_star_iff {C : Type u} [SmallCategory C] {x y : C}
    (f : x ⟶ y) :
    IsCoCartesianEdge (nerveMap (Functor.star C)) (ComposableArrows.mk₁ f) ↔ IsIso f := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  constructor
  · intro h
    obtain ⟨g, ⟨-, hg⟩, -⟩ := h (𝟙 x) (𝟙 _) (Subsingleton.elim _ _)
    obtain ⟨k, -, hk⟩ := h f (𝟙 _) (Subsingleton.elim _ _)
    have h1 : g ≫ f = k :=
      hk _ ⟨Subsingleton.elim _ _, by rw [← Category.assoc, hg, Category.id_comp]⟩
    have h2 : 𝟙 y = k := hk _ ⟨Subsingleton.elim _ _, Category.comp_id _⟩
    exact ⟨g, hg, h1.trans h2.symm⟩
  · intro hf z g w _
    refine ⟨inv f ≫ g, ⟨Subsingleton.elim _ _, by simp⟩, fun h' hh' => ?_⟩
    rw [← hh'.2, IsIso.inv_hom_id_assoc]

/-- An edge of a simplicial subset `A` of `X` is not coCartesian for the inclusion of `A` as
soon as it is the face opposite to the vertex `2` of a `2`-simplex of `X` that does not lie in
`A` but whose face opposite to the vertex `1` does. -/
theorem not_isCoCartesianEdge_ι_of_notMem (A : X.Subcomplex) (τ : X _⦋2⦌)
    (h₂ : X.δ 2 τ ∈ A.obj _) (h₁ : X.δ 1 τ ∈ A.obj _) (hτ : τ ∉ A.obj _) :
    ¬ IsCoCartesianEdge A.ι (⟨X.δ 2 τ, h₂⟩ : (A : SSet.{u}) _⦋1⦌) :=
  not_isCoCartesianEdge_ι A τ h₂ h₁ hτ

/-- In every dimension, the edge from `0` to `1` of the horn `Λ[n + 2, 0]` is not coCartesian
for the inclusion of the horn in its simplex: the identity of the horn lies over the identity of
the simplex and has no filler.  So the filling condition cannot be cut off at any dimension. -/
theorem not_isCoCartesianEdge_horn_ι (n : ℕ) :
    ¬ IsCoCartesianEdge (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι
      (hornInitialEdge n) := by
  intro h
  obtain ⟨σ, -, hσ⟩ := h n (𝟙 _) (𝟙 _) (by simp) rfl
  have hmem : SSet.yonedaEquiv (𝟙 (Δ[n + 2] : SSet.{u})) ∈
      (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj _ := by
    rw [← hσ, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv σ).2
  exact objEquiv_symm_notMem_horn_of_isIso 0 (𝟙 ⦋n + 2⦌) hmem

/-- In the nerve of the category of finite families of propositions over the nerve of pointed
finite sets, the edge of a morphism `f : X ⟶ Y` is coCartesian exactly when each member of `Y`
is the disjunction of the members of `X` sent to it. -/
theorem isCoCartesianEdge_truthValues_iff {X Y : PropFam.{u}} (f : X ⟶ Y) :
    IsCoCartesianEdge PropFam.proj (ComposableArrows.mk₁ f) ↔
      ∀ b, Y.mem b ↔ ∃ a, f.1 a = some b ∧ X.mem a :=
  PropFam.isCoCartesianEdge_iff f

/-! ### CoCartesian fibrations -/

/-- An isomorphism of simplicial sets is a coCartesian fibration. -/
theorem isCoCartesianFibration_of_isIso (p : X ⟶ S) [IsIso p] : IsCoCartesianFibration p := by
  refine ⟨⟨fun _ _ _ _ => inferInstance⟩, fun x f hf => ⟨(inv p).app _ f, ?_, ?_,
    isCoCartesianEdge_of_isIso p _⟩⟩
  · have h1 : X.δ 1 ((inv p).app _ f) = (inv p).app _ (S.δ 1 f) :=
      (SSet.δ_naturality_apply (inv p) 1 f).symm
    rw [h1, hf]
    exact congrArg (fun φ => φ.app _ x) (IsIso.hom_inv_id p)
  · exact congrArg (fun φ => φ.app _ f) (IsIso.inv_hom_id p)

/-- The inclusion of a full simplicial subset is an inner fibration. -/
theorem innerFibration_fullSubcomplex_ι (P : Set (X _⦋0⦌)) :
    InnerFibration (fullSubcomplex X P).ι := by
  rw [innerFibration_iff]
  intro A B' ι hι
  obtain ⟨i, h0, hn⟩ := hι
  constructor
  intro σ₀ τ sq
  have hrange : Subcomplex.range τ ≤ fullSubcomplex _ P := by
    apply range_le_fullSubcomplex
    intro y
    have hy : y ∈ (SSet.horn _ i).obj (op ⦋0⦌) := by
      rw [SSet.horn_obj_zero]; trivial
    have h1 : (σ₀.app (op ⦋0⦌) ⟨y, hy⟩).1 = τ.app (op ⦋0⦌) y :=
      congr_arg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) sq.w
    have h2 := (σ₀.app (op ⦋0⦌) ⟨y, hy⟩).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply, h1] at h2
    exact h2
  refine ⟨⟨⟨Subcomplex.lift τ hrange, ?_, Subcomplex.lift_ι _ _⟩⟩⟩
  rw [← cancel_mono (fullSubcomplex _ P).ι, Category.assoc, Subcomplex.lift_ι, sq.w]

/-- The inclusion of the full simplicial subset spanned by a set `P` of vertices is a
coCartesian fibration exactly when `P` contains the target of every edge whose source lies in
`P`. -/
theorem isCoCartesianFibration_fullSubcomplex_ι_iff (P : Set (X _⦋0⦌)) :
    IsCoCartesianFibration (fullSubcomplex X P).ι ↔
      ∀ f : X _⦋1⦌, X.δ 1 f ∈ P → X.δ 0 f ∈ P := by
  constructor
  · rintro ⟨-, h⟩ f hf
    obtain ⟨e, -, he, -⟩ := h ⟨X.δ 1 f, (vertex_mem_fullSubcomplex_iff _).2 hf⟩ f rfl
    have hmem : f ∈ (fullSubcomplex X P).obj _ := he ▸ e.2
    exact (vertex_mem_fullSubcomplex_iff _).1 ((fullSubcomplex X P).map _ hmem)
  · intro h
    refine ⟨innerFibration_fullSubcomplex_ι P, fun x f hf => ?_⟩
    have hx : X.δ 1 f ∈ P := hf ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2
    have hmem : f ∈ (fullSubcomplex X P).obj _ :=
      (FullSubcomplexSanity.edge_mem_iff f).2 ⟨hx, h f hx⟩
    exact ⟨⟨f, hmem⟩, Subtype.ext hf, rfl, isCoCartesianEdge_fullSubcomplex_ι P _⟩

/-- The map from the horn `Λ[2, 1]` to a point is not a coCartesian fibration: its edges lift,
but it is not an inner fibration, as the horn has no filler. -/
theorem not_isCoCartesianFibration_horn_two_one (p : (Λ[2, 1] : SSet.{u}) ⟶ Δ[0]) :
    ¬ IsCoCartesianFibration p := by
  rintro ⟨h, -⟩
  have hl : HasLiftingProperty (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι p :=
    h.mem _ (innerHornInclusions.intro (n := 0) 1 (by decide) (by decide))
  let c : (Δ[2] : SSet.{u}) ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have sq : CommSq (𝟙 (Λ[2, 1] : SSet.{u})) Λ[2, 1].ι p c := ⟨by ext⟩
  let top : (Δ[2] : SSet.{u}) _⦋2⦌ := yonedaEquiv (𝟙 Δ[2])
  have htop : (sq.lift.app _ top).1 = top := by
    apply stdSimplex.ext
    intro i
    let w : (Λ[2, 1] : SSet.{u}) _⦋0⦌ := horn.const 0 1 i (op ⦋0⦌)
    have h1 := congrArg (fun φ => (φ.app (op ⦋0⦌) w).1 0) sq.fac_left
    have h2 := NatTrans.naturality_apply sq.lift (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op top
    have h3 : (Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op top = w.1 := by
      apply stdSimplex.ext; intro j; rfl
    rw [h3] at h2
    have h4 := congrArg (fun y => y.1 0) h2
    exact h4.symm.trans h1
  have hmem : top ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj _ := htop ▸ (sq.lift.app _ top).2
  exact objEquiv_symm_notMem_horn_of_isIso (1 : Fin 3) (𝟙 ⦋2⦌) hmem

/-- The nerve of the projection from the category of elements of a functor to sets is a
coCartesian fibration. -/
theorem isCoCartesianFibration_nerveMap_elements {B : Type u} [Category.{v} B]
    (F : B ⥤ Type u) : IsCoCartesianFibration (nerveMap (CategoryOfElements.π F)) :=
  isCoCartesianFibration_nerveMap_π F

/-- The nerve of the category of finite families of propositions is a coCartesian fibration
over the nerve of pointed finite sets. -/
theorem isCoCartesianFibration_truthValues : IsCoCartesianFibration PropFam.proj.{u} :=
  PropFam.isCoCartesianFibration_proj

/-! ### Functors associated to edges -/

/-- For the identity of a simplicial set the fibres are points, and every map between the
fibres over the ends of an edge is associated to that edge. -/
theorem isAssociatedFunctor_id {s t : S _⦋0⦌} (f : Edge s t)
    (F : (fibre (𝟙 S) s : SSet.{u}) ⟶ fibre (𝟙 S) t) :
    IsAssociatedFunctor (𝟙 S) f F := by
  refine ⟨snd _ _ ≫ yonedaEquiv.symm f.edge,
    ⟨Category.comp_id _, fun k => isCoCartesianEdge_id _⟩, ?_, ?_⟩
  · rw [ι₀_snd_yonedaEquiv_symm, f.src_eq]
    exact (fibre_ι_comp (𝟙 S) s).symm.trans (Category.comp_id _)
  · rw [ι₁_snd_yonedaEquiv_symm, f.tgt_eq]
    have h1 : (fibre (𝟙 S) t).ι = const t :=
      (Category.comp_id _).symm.trans (fibre_ι_comp (𝟙 S) t)
    rw [h1, comp_const]

/-- For the nerve of the category of elements of a functor `F` to sets, the map between the
fibres induced by `F.map f` is a functor associated to the edge of `f`. -/
theorem isAssociatedFunctor_elements {B : Type u} [Category.{v} B] (F : B ⥤ Type u)
    {b b' : B} (f : b ⟶ b') :
    IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk f)
      (fibreElementsMap F f) :=
  isAssociatedFunctor_fibreElementsMap F f

/-- For the nerve of the category of finite families of propositions, pushforward of families
along a pointed map, which takes disjunctions over the fibres of the map, is a functor
associated to the edge of that map. -/
theorem isAssociatedFunctor_truthValues {m k : ℕ} (α : FinPtd.of.{u} m ⟶ FinPtd.of k) :
    IsAssociatedFunctor PropFam.proj.{u} (nerve.edgeMk α) (PropFam.pushMap α) :=
  PropFam.isAssociatedFunctor_pushMap α

/-! ### Further tests: the universal property in dimension two, preorders, vertices -/

/-- A coCartesian edge `e` has the universal property in dimension `2`: an edge `h` with the
same source factors through `e` over any `2`-simplex of the base whose faces opposite to the
vertices `2` and `1` are the images of `e` and of `h`. -/
theorem exists_two_simplex_of_isCoCartesianEdge {p : X ⟶ S} {e : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) (h : X _⦋1⦌) (hs : X.δ 1 h = X.δ 1 e) (τ : S _⦋2⦌)
    (h₂ : S.δ 2 τ = p.app _ e) (h₁ : S.δ 1 τ = p.app _ h) :
    ∃ σ : X _⦋2⦌, X.δ 2 σ = e ∧ X.δ 1 σ = h ∧ p.app _ σ = τ :=
  he.exists_two_simplex h hs τ h₂ h₁

section Preorder

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- For the map of nerves induced by a monotone map `f : Q → P` of preorders, the edge `a ≤ b`
is coCartesian exactly when `b` is the least element above `a` whose image is above `f b`. -/
theorem isCoCartesianEdge_nerveMap_monotone_iff (f : Q → P) (hf : Monotone f) {a b : Q}
    (hab : a ≤ b) :
    IsCoCartesianEdge (nerveMap hf.functor) (ComposableArrows.mk₁ (homOfLE hab)) ↔
      ∀ z, a ≤ z → f b ≤ f z → b ≤ z := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  constructor
  · intro H z haz hbz
    obtain ⟨h, -, -⟩ := H (homOfLE haz)
      (homOfLE (show hf.functor.obj b ≤ hf.functor.obj z from hbz)) (Subsingleton.elim _ _)
    exact leOfHom h
  · intro H z g w _
    exact ⟨homOfLE (H z (leOfHom g) (leOfHom w)), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Over a point, an edge `a ≤ b` of the nerve of the natural numbers is coCartesian exactly
when it is degenerate. -/
theorem isCoCartesianEdge_nerveMap_nat_punit_iff
    (hf : Monotone fun _ : ℕ ↦ (PUnit.unit : PUnit.{1})) {a b : ℕ} (hab : a ≤ b) :
    IsCoCartesianEdge (nerveMap hf.functor) (ComposableArrows.mk₁ (homOfLE hab)) ↔ a = b := by
  rw [isCoCartesianEdge_nerveMap_monotone_iff _ hf hab]
  exact ⟨fun H ↦ le_antisymm hab (H a (le_refl a) (le_refl _)), fun h z haz _ ↦ h ▸ haz⟩

/-- The map of nerves induced by a monotone map `f : Q → P` of preorders is a coCartesian
fibration exactly when every `p` above `f x` is the image of a least element `y` above `x`
whose image is above `p`. -/
theorem isCoCartesianFibration_nerveMap_monotone_iff (f : Q → P) (hf : Monotone f) :
    IsCoCartesianFibration (nerveMap hf.functor) ↔
      ∀ x p, f x ≤ p → ∃ y, x ≤ y ∧ f y = p ∧ ∀ z, x ≤ z → p ≤ f z → y ≤ z := by
  constructor
  · rintro ⟨-, H⟩ x p hxp
    obtain ⟨e, he, hpe, hcc⟩ := H (nerveEquiv.symm x)
      (ComposableArrows.mk₁ (homOfLE (show hf.functor.obj x ≤ p from hxp)))
      (ComposableArrows.ext₀ rfl)
    obtain ⟨c, y, w, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hc : c = x := congrArg (fun s : ComposableArrows Q 0 ↦ s.obj 0) he
    subst hc
    have hy : f y = p := congrArg (fun s : ComposableArrows P 1 ↦ s.obj 1) hpe
    subst hy
    have hw : w = homOfLE (leOfHom w) := Subsingleton.elim _ _
    rw [hw] at hcc
    exact ⟨y, leOfHom w, rfl, (isCoCartesianEdge_nerveMap_monotone_iff f hf (leOfHom w)).1 hcc⟩
  · intro H
    refine ⟨innerFibration_nerveMap _, fun x e hxe ↦ ?_⟩
    obtain ⟨x', p, w, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    have hx' : x' = f x := congrArg (fun s : ComposableArrows P 0 ↦ s.obj 0) hxe
    subst hx'
    obtain ⟨y, hxy, rfl, hz⟩ := H x p (leOfHom w)
    refine ⟨ComposableArrows.mk₁ (homOfLE hxy), ComposableArrows.ext₀ rfl, ?_,
      (isCoCartesianEdge_nerveMap_monotone_iff f hf hxy).2 hz⟩
    rw [nerveMap_app_mk₁]
    exact congrArg ComposableArrows.mk₁ (Subsingleton.elim _ _)

/-- The map of nerves induced by the successor map of the natural numbers, the inclusion of
an upper set, is a coCartesian fibration. -/
theorem isCoCartesianFibration_nerveMap_succ (hf : Monotone Nat.succ) :
    IsCoCartesianFibration (nerveMap hf.functor) := by
  rw [isCoCartesianFibration_nerveMap_monotone_iff _ hf]
  intro x p hxp
  obtain ⟨y, rfl⟩ : ∃ y, p = y + 1 := ⟨p - 1, by have : x + 1 ≤ p := hxp; omega⟩
  exact ⟨y, Nat.le_of_succ_le_succ hxp, rfl, fun z _ hz ↦ Nat.le_of_succ_le_succ hz⟩

/-- The inclusion of the nerve of a nonempty initial segment `Fin n` of the natural numbers is
not a coCartesian fibration. -/
theorem not_isCoCartesianFibration_nerveMap_finVal (n : ℕ) (hn : 0 < n)
    (hf : Monotone (Fin.val : Fin n → ℕ)) : ¬ IsCoCartesianFibration (nerveMap hf.functor) := by
  rw [isCoCartesianFibration_nerveMap_monotone_iff _ hf]
  intro H
  obtain ⟨y, -, hy, -⟩ := H ⟨0, hn⟩ n (Nat.zero_le n)
  exact absurd hy (ne_of_lt y.2)

/-- For the map of nerves induced by a monotone map `f : Q → P` of preorders, a functor
associated to the edge `a ≤ b` sends a vertex `x` of the fibre over `a` to a vertex lying below
every `z` above `x` whose image is above `b`: its value is the least such element. -/
theorem le_of_isAssociatedFunctor_nerveMap_monotone (f : Q → P) (hf : Monotone f) {a b : P}
    (hab : a ≤ b)
    (F : (fibre (nerveMap hf.functor) (nerveEquiv.symm a) : SSet.{u}) ⟶
      fibre (nerveMap hf.functor) (nerveEquiv.symm b))
    (hF : IsAssociatedFunctor (nerveMap hf.functor) (nerve.edgeMk (homOfLE hab)) F)
    (x : (fibre (nerveMap hf.functor) (nerveEquiv.symm a) : SSet.{u}) _⦋0⦌) (z : Q)
    (hxz : nerveEquiv ((fibre (nerveMap hf.functor) (nerveEquiv.symm a)).ι.app _ x) ≤ z)
    (hbz : b ≤ f z) :
    nerveEquiv ((fibre (nerveMap hf.functor) (nerveEquiv.symm b)).ι.app _ (F.app _ x)) ≤ z := by
  obtain ⟨e, he1, he0, hpe, hcc⟩ := hF.exists_isCoCartesianEdge x
  obtain ⟨c, y, w, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hw : w = homOfLE (leOfHom w) := Subsingleton.elim _ _
  rw [hw] at hcc
  have hc : c = nerveEquiv x.1 := congrArg (fun s : ComposableArrows Q 0 ↦ s.obj 0) he1
  have hy : y = nerveEquiv (F.app _ x).1 := congrArg (fun s : ComposableArrows Q 0 ↦ s.obj 0) he0
  have hfy : f y = b := congrArg (fun s : ComposableArrows P 1 ↦ s.obj 1) hpe
  have H := (isCoCartesianEdge_nerveMap_monotone_iff f hf (leOfHom w)).1 hcc z
    (hc ▸ hxz) (hfy ▸ hbz)
  exact hy ▸ H

end Preorder

/-- For the nerve of the category of elements of `F : B ⥤ Type u` over the nerve of `B`, every
morphism `f : b ⟶ b'` of `B` has an associated functor between the fibres; it sends the vertex
`⟨b, a⟩` of the fibre over `b` to the vertex `⟨b', F.map f a⟩` of the fibre over `b'`. -/
theorem exists_isAssociatedFunctor_nerveMap_elements {B : Type u} [Category.{v} B]
    (F : B ⥤ Type u) {b b' : B} (f : b ⟶ b') :
    ∃ G : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) ⟶
        (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b') : SSet.{max u v}),
      IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk f) G ∧
        ∀ (a : F.obj b) (ha : nerveEquiv.symm (F.elementsMk b a) ∈
            (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b)).obj (op ⦋0⦌)),
          (G.app (op ⦋0⦌) ⟨nerveEquiv.symm (F.elementsMk b a), ha⟩).1 =
            nerveEquiv.symm (F.elementsMk b' (F.map f a)) := by
  refine ⟨fibreElementsMap F f, isAssociatedFunctor_fibreElementsMap F f, fun a ha ↦ ?_⟩
  have hk : (⟨nerveEquiv.symm (F.elementsMk b a), ha⟩ :
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) _⦋0⦌) =
      (fibreElementsEquiv F b (op ⦋0⦌)).symm a :=
    Subtype.ext (fibreElementsEquiv_symm_zero_val F b a).symm
  rw [hk, fibreElementsMap_app_symm]
  exact fibreElementsEquiv_symm_zero_val F b' (F.map f a)

/-- For the nerve of the category of finite families of propositions, pushforward along a
pointed map is the only functor associated to the edge of that map. -/
theorem isAssociatedFunctor_truthValues_iff {m k : ℕ} (α : FinPtd.of.{u} m ⟶ FinPtd.of k)
    (F : (fibre PropFam.proj.{u} (NFin.pt m) : SSet.{u}) ⟶ fibre PropFam.proj.{u} (NFin.pt k)) :
    IsAssociatedFunctor PropFam.proj.{u} (nerve.edgeMk α) F ↔ F = PropFam.pushMap α :=
  PropFam.isAssociatedFunctor_iff α F

/-- For the nerve of the category of finite families of propositions, the functor that takes
the first member of a pair, which is associated to the edge of `ρ^0`, is not associated to the
edge of the map sending both `1` and `2` to `1`: the functor associated to that edge takes the
disjunction of the pair. -/
theorem not_isAssociatedFunctor_truthValues_fold_rho :
    ¬ IsAssociatedFunctor PropFam.proj.{u} (nerve.edgeMk (FinPtd.fold.{u} 2))
      (PropFam.pushMap (m := 2) (k := 1) (FinPtd.rho.{u} 2 0)) := by
  intro h
  have h₁ := (PropFam.isAssociatedFunctor_iff _ _).1 h
  have h₂ : nerveMap (PropFam.pushFunctor.{u} (FinPtd.rho.{u} 2 0)) =
      nerveMap (PropFam.pushFunctor (FinPtd.fold.{u} 2)) := by
    unfold PropFam.pushMap at h₁
    rwa [cancel_epi, cancel_mono] at h₁
  have h₃ := congrArg (fun φ => (nerveEquiv (φ.app (op ⦋0⦌)
    (nerveEquiv.symm (⟨fun i => i = 1⟩ : PropFam.Fibre.{u} 2)))).mem 0) h₂
  have h₄ : PropFam.push (FinPtd.fold.{u} 2) (fun i : Fin 2 => i = 1) 0 := ⟨1, rfl, rfl⟩
  have h₅ : PropFam.push (FinPtd.rho.{u} 2 0) (fun i : Fin 2 => i = 1) 0 :=
    (show PropFam.push (FinPtd.rho.{u} 2 0) (fun i : Fin 2 => i = 1) 0 =
      PropFam.push (FinPtd.fold.{u} 2) (fun i : Fin 2 => i = 1) 0 from h₃).mpr h₄
  exact absurd ((PropFam.push_rho (0 : Fin 2) (fun i : Fin 2 => i = 1) 0).1 h₅) (by decide)

/-! ### Uniqueness of associated functors: further tests -/

/-- For the nerve of the category of elements of `F : B ⥤ Type u`, every functor associated to
the edge of a morphism `f : b ⟶ b'` of `B` sends the vertex `⟨b, a⟩` of the fibre over `b` to
the vertex `⟨b', F.map f a⟩` of the fibre over `b'`. -/
theorem app_of_isAssociatedFunctor_nerveMap_elements {B : Type u} [Category.{v} B]
    (F : B ⥤ Type u) {b b' : B} (f : b ⟶ b')
    {G : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) ⟶
        (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b') : SSet.{max u v})}
    (hG : IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk f) G)
    (a : F.obj b) (ha : nerveEquiv.symm (F.elementsMk b a) ∈
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b)).obj (op ⦋0⦌)) :
    (G.app (op ⦋0⦌) ⟨nerveEquiv.symm (F.elementsMk b a), ha⟩).1 =
      nerveEquiv.symm (F.elementsMk b' (F.map f a)) := by
  have hk : (⟨nerveEquiv.symm (F.elementsMk b a), ha⟩ :
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) _⦋0⦌) =
      (fibreElementsEquiv F b (op ⦋0⦌)).symm a :=
    Subtype.ext (fibreElementsEquiv_symm_zero_val F b a).symm
  rw [hk, hG.app_fibreElementsEquiv_symm F a]
  exact fibreElementsEquiv_symm_zero_val F b' (F.map f a)

/-- For the nerve of the category of elements of a functor to sets, the fibres are discrete,
and two functors associated to the same edge are equal. -/
theorem eq_of_isAssociatedFunctor_nerveMap_elements {B : Type u} [Category.{v} B]
    (F : B ⥤ Type u) {b b' : B} (f : b ⟶ b')
    {G G' : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) ⟶
        (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b') : SSet.{max u v})}
    (hG : IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk f) G)
    (hG' : IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk f) G') :
    G = G' :=
  (hG.eq_fibreElementsMap F).trans (hG'.eq_fibreElementsMap F).symm

/-- A functor associated to the edge of a pointed map `α`, for the nerve of the category of
finite families of propositions, sends a family `q` to the family whose member at `b` is the
disjunction of the members of `q` at the points that `α` sends to `b`. -/
theorem app_of_isAssociatedFunctor_truthValues {m k : ℕ} (α : FinPtd.of.{u} m ⟶ FinPtd.of k)
    {F : (fibre PropFam.proj.{u} (NFin.pt m) : SSet.{u}) ⟶ fibre PropFam.proj.{u} (NFin.pt k)}
    (hF : IsAssociatedFunctor PropFam.proj.{u} (nerve.edgeMk α) F)
    (x : (fibre PropFam.proj.{u} (NFin.pt m) : SSet.{u}) _⦋0⦌) {q : Fin m → Prop}
    (hx : nerveEquiv x.1 = PropFam.of q) :
    nerveEquiv (F.app _ x).1 = PropFam.of fun b => ∃ a, α a = some b ∧ q a :=
  PropFam.nerveEquiv_app_of_isAssociatedFunctor α hF x hx

/-- The identity of the fibre over `{*, 1}` of the nerve of the category of finite families of
propositions is not a functor associated to the edge of the pointed map from `{*, 1}` to itself
that sends every point to the base point: a functor associated to that edge sends every
proposition to the false one. -/
theorem not_isAssociatedFunctor_truthValues_id :
    ¬ IsAssociatedFunctor PropFam.proj.{u}
      (nerve.edgeMk (show FinPtd.of.{u} 1 ⟶ FinPtd.of 1 from fun _ => none))
      (𝟙 (fibre PropFam.proj.{u} (NFin.pt 1) : SSet.{u})) := by
  intro h
  have hx := PropFam.nerveEquiv_fibreIso_hom_app (n := 1) (nerveEquiv.symm ⟨fun _ => True⟩)
  have key := (app_of_isAssociatedFunctor_truthValues _ h _ hx).symm.trans hx
  obtain ⟨b, a, hab, -⟩ := (congrArg PropFam.any key).mpr ⟨0, trivial⟩
  exact absurd hab (by simp)

/-! ### Base change, and the base `Δ[1]` of the source -/

/-- Base change of coCartesian edges: in a pullback square with vertical maps `q` and `p`, an
edge of the source of `q` whose image is `p`-coCartesian is `q`-coCartesian. -/
theorem isCoCartesianEdge_of_isPullback {X' S' : SSet.{u}} {g' : X' ⟶ X} {q : X' ⟶ S'}
    {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback g' q p g) (e : X' _⦋1⦌)
    (he : IsCoCartesianEdge p (g'.app _ e)) : IsCoCartesianEdge q e := by
  intro n σ₀ τ hσ₀ he₀
  obtain ⟨σ, h₁, h₂⟩ := he n (σ₀ ≫ g') (τ ≫ g)
    (by rw [Category.assoc, sq.w, ← Category.assoc, hσ₀, Category.assoc])
    (by rw [NatTrans.comp_app, types_comp_apply, he₀])
  refine ⟨sq.lift σ τ h₂, sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, h₁]
  · rw [Category.assoc, sq.lift_snd, hσ₀]

/-- Base change of coCartesian transformations along an edge: if `q` is the pullback of `p`
along the map `Δ[1] ⟶ S` classifying the edge `f`, then a `p`-coCartesian transformation over
`f` induces a `q`-coCartesian transformation over the non-degenerate edge of `Δ[1]`. -/
theorem isCoCartesianTransformation_lift_of_isPullback {X' : SSet.{u}} {p : X ⟶ S}
    {f : S _⦋1⦌} {g' : X' ⟶ X} {q : X' ⟶ Δ[1]} (sq : IsPullback g' q p (yonedaEquiv.symm f))
    {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ X} (hh : IsCoCartesianTransformation p f h) :
    IsCoCartesianTransformation q (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
      (sq.lift h (snd K Δ[1]) hh.1) := by
  refine ⟨?_, fun k => isCoCartesianEdge_of_isPullback sq _ ?_⟩
  · rw [sq.lift_snd, Equiv.symm_apply_apply, Category.comp_id]
  · have := hh.2 k
    rwa [← yonedaEquiv_comp, Category.assoc, sq.lift_fst]

/-- Over the base `Δ[1]` of the source, with `f` the non-degenerate edge: a map `F` between
the fibres of `p : X ⟶ Δ[1]` is associated to `f` exactly when there is a map `h` from the
fibre over the source of `f` times `Δ[1]` to `X` that commutes with the projections to `Δ[1]`,
restricts to the inclusion of the fibre at `0` and to `F` at `1`, and restricts to a
`p`-coCartesian edge at every vertex of the fibre. -/
theorem isAssociatedFunctor_stdSimplex_one_iff (p : X ⟶ Δ[1]) {s t : (Δ[1] : SSet.{u}) _⦋0⦌}
    (f : Edge s t) (hf : f.edge = yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (F : (fibre p s : SSet.{u}) ⟶ fibre p t) :
    IsAssociatedFunctor p f F ↔
      ∃ h : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X, h ≫ p = snd _ _ ∧
        ι₀ ≫ h = (fibre p s).ι ∧ ι₁ ≫ h = F ≫ (fibre p t).ι ∧
        ∀ x : (fibre p s : SSet.{u}) _⦋0⦌,
          IsCoCartesianEdge p (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ h)) := by
  have key : ∀ h : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X,
      h ≫ p = snd _ _ ≫ yonedaEquiv.symm f.edge ↔ h ≫ p = snd _ _ := fun h => by
    rw [hf, Equiv.symm_apply_apply, Category.comp_id]
  constructor
  · rintro ⟨h, ⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨h, (key h).1 h₁, h₃, h₄, h₂⟩
  · rintro ⟨h, h₁, h₃, h₄, h₂⟩
    exact ⟨h, ⟨(key h).2 h₁, h₂⟩, h₃, h₄⟩

/-- A functor associated to an edge `f` is associated, in the sense of the source, for the
pullback along `f`: let `q : X' ⟶ Δ[1]` be the pullback of `p` along the map classifying `f`,
with projection `g' : X' ⟶ X`, and let `f'` be the non-degenerate edge of `Δ[1]`.  If `F` is
associated to `f` for `p`, then some `F'` associated to `f'` for `q` corresponds to `F` under
the maps between the fibres induced by `g'`. -/
theorem exists_isAssociatedFunctor_of_isPullback {X' : SSet.{u}} {p : X ⟶ S} {s t : S _⦋0⦌}
    (f : Edge s t) {g' : X' ⟶ X} {q : X' ⟶ Δ[1]}
    (sq : IsPullback g' q p (yonedaEquiv.symm f.edge)) {s' t' : (Δ[1] : SSet.{u}) _⦋0⦌}
    (f' : Edge s' t') (hf' : f'.edge = yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    {F : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F) :
    ∃ (F' : (fibre q s' : SSet.{u}) ⟶ fibre q t') (φ : (fibre q s' : SSet.{u}) ⟶ fibre p s),
      IsAssociatedFunctor q f' F' ∧ φ ≫ (fibre p s).ι = (fibre q s').ι ≫ g' ∧
        F' ≫ (fibre q t').ι ≫ g' = φ ≫ F ≫ (fibre p t).ι := by
  obtain ⟨h, hh, h₀, h₁⟩ := hF
  have hid : yonedaEquiv.symm f'.edge = 𝟙 (Δ[1] : SSet.{u}) := by
    rw [hf', Equiv.symm_apply_apply]
  have hs : (ι₀ : (fibre q s' : SSet.{u}) ⟶ _ ⊗ Δ[1]) ≫ snd _ _ = const s' := by
    have := ι₀_snd_yonedaEquiv_symm (K := (fibre q s' : SSet.{u})) f'.edge
    rwa [hid, Category.comp_id, f'.src_eq] at this
  have ht : (ι₁ : (fibre q s' : SSet.{u}) ⟶ _ ⊗ Δ[1]) ≫ snd _ _ = const t' := by
    have := ι₁_snd_yonedaEquiv_symm (K := (fibre q s' : SSet.{u})) f'.edge
    rwa [hid, Category.comp_id, f'.tgt_eq] at this
  have hsrc : (yonedaEquiv.symm f.edge).app _ s' = s := by
    refine Eq.trans ?_ f.src_eq
    rw [← f'.src_eq, hf', SSet.δ_naturality_apply, yonedaEquiv_symm_app_id]
  let φ : (fibre q s' : SSet.{u}) ⟶ fibre p s :=
    Subcomplex.lift ((fibre q s').ι ≫ g') (range_le_fibre p s _ (by
      rw [Category.assoc, sq.w, ← Category.assoc, fibre_ι_comp, const_comp, hsrc]))
  have hφ : φ ≫ (fibre p s).ι = (fibre q s').ι ≫ g' := Subcomplex.lift_ι _ _
  let h' : (fibre q s' : SSet.{u}) ⊗ Δ[1] ⟶ X' := (φ ▷ Δ[1]) ≫ sq.lift h (snd _ _) hh.1
  have hq : h' ≫ q = snd _ _ := by
    rw [Category.assoc, sq.lift_snd]; rfl
  have hg : h' ≫ g' = (φ ▷ Δ[1]) ≫ h := by
    rw [Category.assoc, sq.lift_fst]
  let F' : (fibre q s' : SSet.{u}) ⟶ fibre q t' :=
    Subcomplex.lift (ι₁ ≫ h') (range_le_fibre q t' _ (by rw [Category.assoc, hq, ht]))
  have hF' : F' ≫ (fibre q t').ι = ι₁ ≫ h' := Subcomplex.lift_ι _ _
  refine ⟨F', φ, ⟨h', ⟨by rw [hq, hid, Category.comp_id], fun k => ?_⟩, ?_, hF'.symm⟩, hφ, ?_⟩
  · refine isCoCartesianEdge_of_isPullback sq _ ?_
    have := hh.2 (φ.app _ k)
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hg]
    have e : lift (const k) (𝟙 Δ[1]) ≫ (φ ▷ Δ[1]) = lift (const (φ.app _ k)) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    rwa [← Category.assoc, e]
  · refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, hg, ← Category.assoc, ι₀_comp, Category.assoc, h₀, hφ]
    · rw [Category.assoc, hq, hs, fibre_ι_comp]
  · rw [← Category.assoc, hF', Category.assoc, hg, ← Category.assoc, ι₁_comp, Category.assoc,
      h₁]

/-! ### Composition and base change of coCartesian fibrations -/

/-- CoCartesian edges and composition: for maps `p : X ⟶ Y` and `q : Y ⟶ Z`, a `p`-coCartesian
edge whose image is `q`-coCartesian is coCartesian for the composite. -/
theorem isCoCartesianEdge_comp {Y Z : SSet.{u}} {p : X ⟶ Y} {q : Y ⟶ Z} {e : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) (hpe : IsCoCartesianEdge q (p.app _ e)) :
    IsCoCartesianEdge (p ≫ q) e := by
  intro n σ₀ τ hσ₀ he₀
  obtain ⟨τ', h₁, h₂⟩ := hpe n (σ₀ ≫ p) τ (by rw [Category.assoc, hσ₀])
    (by rw [NatTrans.comp_app, types_comp_apply, he₀])
  obtain ⟨σ, h₃, h₄⟩ := he n σ₀ τ' h₁.symm he₀
  exact ⟨σ, h₃, by rw [← Category.assoc, h₄, h₂]⟩

/-- The composite of two coCartesian fibrations is a coCartesian fibration. -/
theorem isCoCartesianFibration_comp {Y Z : SSet.{u}} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (p ≫ q) := by
  refine ⟨⟨innerFibrations.comp_mem _ _ hp.1.mem hq.1.mem⟩, fun x f hf ↦ ?_⟩
  obtain ⟨e₁, he₁, hqe₁, hco₁⟩ := hq.2 (p.app _ x) f hf
  obtain ⟨e, he, hpe, hco⟩ := hp.2 x e₁ he₁
  refine ⟨e, he, ?_, isCoCartesianEdge_comp hco (hpe ▸ hco₁)⟩
  rw [NatTrans.comp_app, types_comp_apply, hpe, hqe₁]

/-- Base change of coCartesian fibrations: in a pullback square with vertical maps `q` and
`p`, if `p` is a coCartesian fibration then so is `q`. -/
theorem isCoCartesianFibration_of_isPullback {X' S' : SSet.{u}} {g' : X' ⟶ X} {q : X' ⟶ S'}
    {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback g' q p g) (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration q := by
  refine ⟨⟨MorphismProperty.of_isPullback sq hp.1.mem⟩, fun x' f' hf' ↦ ?_⟩
  have hw : ∀ {m : SimplexCategoryᵒᵖ} (y : X'.obj m),
      p.app m (g'.app m y) = g.app m (q.app m y) := fun {m} y ↦
    congrFun (congrArg (fun φ : X' ⟶ S ↦ (φ.app m : _ → _)) sq.w) y
  have hf : S.δ 1 (g.app _ f') = p.app _ (g'.app _ x') := by
    rw [hw, ← hf']
    exact (NatTrans.naturality_apply g _ f').symm
  obtain ⟨e, he, hpe, hco⟩ := hp.2 (g'.app _ x') (g.app _ f') hf
  have hl : SSet.yonedaEquiv.symm e ≫ p = SSet.yonedaEquiv.symm f' ≫ g :=
    (SSet.yonedaEquiv_symm_comp e p).trans
      ((congrArg SSet.yonedaEquiv.symm hpe).trans (SSet.yonedaEquiv_symm_comp f' g).symm)
  have h₁ : g'.app _ (SSet.yonedaEquiv (sq.lift _ _ hl)) = e :=
    (SSet.yonedaEquiv_comp (sq.lift _ _ hl) g').symm.trans
      ((congrArg SSet.yonedaEquiv (sq.lift_fst _ _ hl)).trans (Equiv.apply_symm_apply _ e))
  have h₂ : q.app _ (SSet.yonedaEquiv (sq.lift _ _ hl)) = f' :=
    (SSet.yonedaEquiv_comp (sq.lift _ _ hl) q).symm.trans
      ((congrArg SSet.yonedaEquiv (sq.lift_snd _ _ hl)).trans (Equiv.apply_symm_apply _ f'))
  have hco' : IsCoCartesianEdge p (g'.app _ (SSet.yonedaEquiv (sq.lift _ _ hl))) :=
    h₁.symm ▸ hco
  refine ⟨SSet.yonedaEquiv (sq.lift _ _ hl), ?_, h₂, isCoCartesianEdge_of_isPullback sq _ hco'⟩
  apply SSet.yonedaEquiv.symm.injective
  apply sq.hom_ext
  · refine (SSet.yonedaEquiv_symm_comp _ g').trans
      ((congrArg SSet.yonedaEquiv.symm ?_).trans (SSet.yonedaEquiv_symm_comp x' g').symm)
    exact (NatTrans.naturality_apply g' _ _).trans ((congrArg (X.δ 1) h₁).trans he)
  · refine (SSet.yonedaEquiv_symm_comp _ q).trans
      ((congrArg SSet.yonedaEquiv.symm ?_).trans (SSet.yonedaEquiv_symm_comp x' q).symm)
    exact (NatTrans.naturality_apply q _ _).trans ((congrArg (S'.δ 1) h₂).trans hf')

end InfinityCat.CoCartesianSanity
