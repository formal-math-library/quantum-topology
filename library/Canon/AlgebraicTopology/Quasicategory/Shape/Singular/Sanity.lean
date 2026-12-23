/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean
  Copyright (c) 2023 Johan Commelin. Authors: Johan Commelin, Joël Riou
-/
import Canon.AlgebraicTopology.Quasicategory.Shape.Singular
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  TopologicalSpace Opposite Enriched.FunctorCategory

namespace ShapeSingular.Sanity

/-- The empty simplicial set. -/
def emptySSet : SSet.{w} := (Functor.const _).obj PEmpty

/-- A vertex of a simplicial set from any simplex. -/
def vertexOf {A : SSet.{w}} {n : SimplexCategoryᵒᵖ} (a : A.obj n) : A _⦋0⦌ :=
  A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a

/-- The map out of a simplicial set with no vertex. -/
def fromIsEmpty {A : SSet.{w}} (hA : IsEmpty (A _⦋0⦌)) (B : SSet.{w}) : A ⟶ B where
  app _ := ↾fun x => (hA.false (vertexOf x)).elim
  naturality _ _ _ := by ext x; exact (hA.false (vertexOf x)).elim

/-- The map out of the empty simplicial set. -/
def fromEmpty (A : SSet.{w}) : emptySSet.{w} ⟶ A :=
  fromIsEmpty ⟨fun x => PEmpty.elim x⟩ A

/-- The map into a simplicial set with subsingleton simplices, given on vertices. -/
def toSubsingleton {A B : SSet.{w}} (hB : ∀ n, Subsingleton (B.obj n)) (v : A _⦋0⦌ → B _⦋0⦌) :
    A ⟶ B where
  app n := ↾fun a => B.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (v (vertexOf a))
  naturality _ _ _ := by ext; exact (hB _).elim _ _

/-- Maps into a simplicial set with subsingleton simplices agree. -/
theorem hom_ext_of_subsingleton {A B : SSet.{w}} (hB : ∀ n, Subsingleton (B.obj n))
    (f g : A ⟶ B) : f = g := by
  ext n a; exact (hB n).elim _ _

/-- A simplicial set with subsingleton simplices is a Kan complex. -/
theorem kanComplex_of_subsingleton {A : SSet.{w}} (hA : ∀ n, Subsingleton (A.obj n)) :
    KanComplex A :=
  KanComplex.iff.2 fun _ i f _ => ⟨stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm
      ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _ (stdSimplex.obj₀Equiv.symm 0)),
    fun _ _ => hom_ext_of_subsingleton hA _ _⟩

instance kanComplex_emptySSet : KanComplex emptySSet.{w} :=
  kanComplex_of_subsingleton fun _ => inferInstanceAs (Subsingleton PEmpty)

/-- `Δ[0]` has one simplex in each degree. -/
theorem subsingleton_stdSimplex_zero (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{w}).obj n) := by
  induction n using Opposite.rec with | op n =>
  exact ⟨fun _ _ => yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

instance kanComplex_stdSimplex_zero : KanComplex (Δ[0] : SSet.{w}) :=
  kanComplex_of_subsingleton subsingleton_stdSimplex_zero

/-- `𝟙_ SSet` has one simplex in each degree. -/
theorem subsingleton_unit (n : SimplexCategoryᵒᵖ) : Subsingleton ((𝟙_ SSet.{w}).obj n) := by
  induction n using Opposite.rec with | op n =>
  exact ⟨fun _ _ => yonedaEquiv.symm.injective (toUnit_unique _ _)⟩

/-- The vertex of `𝟙_ SSet`. -/
noncomputable def pt : (𝟙_ SSet.{w}) _⦋0⦌ := yonedaEquiv (toUnit Δ[0])

/-- `Map(A, B)` has one simplex in each degree at most if `B` does. -/
theorem subsingleton_eHom {A B : SSet.{w}} (hB : ∀ n, Subsingleton (B.obj n)) (n) :
    Subsingleton ((EnrichedCategory.Hom (V := SSet.{w}) A B).obj n) :=
  ⟨fun _ _ => Functor.functorHom_ext fun _ _ => by ext a; exact (hB _).elim _ _⟩

/-- `Map(A, B)` has one simplex in each degree at most if `A` has no vertex. -/
theorem subsingleton_eHom_of_isEmpty {A B : SSet.{w}} (hA : IsEmpty (A _⦋0⦌)) (n) :
    Subsingleton ((EnrichedCategory.Hom (V := SSet.{w}) A B).obj n) :=
  ⟨fun _ _ => Functor.functorHom_ext fun _ _ => by ext a; exact hA.elim (vertexOf a)⟩

/-- Precomposition preserves the homotopy relation. -/
theorem eqvGen_precomp {A B K : SSet.{w}} (f : A ⟶ B) {a b : B ⟶ K}
    (h : Relation.EqvGen (fun a b : B ⟶ K ↦ Nonempty (SSet.Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : A ⟶ K ↦ Nonempty (SSet.Homotopy a b)) (f ≫ a) (f ≫ b) := by
  induction h with
  | rel a b r =>
    obtain ⟨H⟩ := r
    exact Relation.EqvGen.rel _ _ ⟨RelativeMorphism.Homotopy.precomp H
      (RelativeMorphism.botEquiv.symm f) (Subcomplex.isInitialBot.hom_ext _ _)⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Weak equivalences compose. -/
theorem isWeakEquivalence_comp {A B C : SSet.{w}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) : IsWeakEquivalence (f ≫ g) := by
  intro K _
  refine ⟨fun a => ?_, fun h h' hh => ?_⟩
  · obtain ⟨b, hb⟩ := (hf K).1 a
    obtain ⟨c, hc⟩ := (hg K).1 b
    exact ⟨c, by simpa only [Category.assoc] using
      Relation.EqvGen.trans _ _ _ (eqvGen_precomp f hc) hb⟩
  · exact (hg K).2 h h' ((hf K).2 _ _ (by simpa only [Category.assoc] using hh))

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem isWeakEquivalence_of_isIso {A B : SSet.{w}} (f : A ⟶ B) [IsIso f] :
    IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]; exact Relation.EqvGen.refl g
  · simpa only [IsIso.inv_hom_id_assoc] using eqvGen_precomp (inv f) hh

/-- A weak equivalence onto a simplicial set with a vertex has a source with a vertex. -/
theorem nonempty_of_isWeakEquivalence {A B : SSet.{w}} (f : A ⟶ B) (h : IsWeakEquivalence f)
    (b : B _⦋0⦌) : Nonempty (A _⦋0⦌) := by
  by_contra hA
  have hA' : IsEmpty (A _⦋0⦌) := not_nonempty_iff.1 hA
  let g : A ⟶ emptySSet :=
    { app n := ↾fun x ↦ (hA'.false (vertexOf x)).elim
      naturality m _ _ := by ext x; exact (hA'.false (vertexOf x)).elim }
  obtain ⟨k, -⟩ := (h emptySSet).1 g
  exact PEmpty.elim (k.app _ b)

/-- A map between simplicial sets with subsingleton simplices is a weak equivalence if a
vertex of the target forces one of the source. -/
theorem isWeakEquivalence_of_subsingleton {A B : SSet.{w}} (f : A ⟶ B)
    (hA : ∀ n, Subsingleton (A.obj n)) (hB : ∀ n, Subsingleton (B.obj n))
    (h : Nonempty (B _⦋0⦌) → Nonempty (A _⦋0⦌)) : IsWeakEquivalence f := by
  have : IsIso f := ⟨⟨toSubsingleton hA fun b => Classical.choice (h ⟨b⟩),
    hom_ext_of_subsingleton hA _ _, hom_ext_of_subsingleton hB _ _⟩⟩
  exact isWeakEquivalence_of_isIso f

/-- A map to a point is a weak equivalence if some map from its source to a point is. -/
theorem isWeakEquivalence_of_point {A T T' : SSet.{w}} {f : A ⟶ T} (hf : IsWeakEquivalence f)
    (g : A ⟶ T') (hT : ∀ n, Subsingleton (T.obj n)) (hT' : ∀ n, Subsingleton (T'.obj n))
    (t : T _⦋0⦌) (t' : T' _⦋0⦌) : IsWeakEquivalence g := by
  have e : IsWeakEquivalence (stdSimplex.isTerminalObj₀.from T ≫ yonedaEquiv.symm t') :=
    isWeakEquivalence_of_subsingleton _ hT hT' fun _ => ⟨t⟩
  rw [hom_ext_of_subsingleton hT' g (f ≫ _)]
  exact isWeakEquivalence_comp hf e

/-- `Δ[0]` is final in `S`: every `Map(d, Δ[0])` is contractible. -/
theorem isFinal_stdSimplex_zero (d : SSet.{w}) :
    IsWeakEquivalence (toUnit (EnrichedCategory.Hom (V := SSet.{w}) d (Δ[0] : SSet.{w}))) :=
  isWeakEquivalence_of_subsingleton _ (subsingleton_eHom subsingleton_stdSimplex_zero)
    subsingleton_unit fun _ =>
      ⟨(unitHomEquiv _) (eHomEquiv SSet.{w} (stdSimplex.isTerminalObj₀.from d))⟩

/-- The simplicial functor `S → S` constant at the point `Δ[0]`. -/
noncomputable def constPoint : EnrichedFunctor SSet.{w} SSet.{w} SSet.{w} where
  obj _ := Δ[0]
  map _ _ := toUnit _ ≫ eId SSet.{w} (Δ[0] : SSet.{w})
  map_id _ := hom_ext_of_subsingleton (subsingleton_eHom subsingleton_stdSimplex_zero) _ _
  map_comp _ _ _ := hom_ext_of_subsingleton (subsingleton_eHom subsingleton_stdSimplex_zero) _ _

/-- The identity geometric morphism of any ∞-topos is a shape equivalence. -/
theorem isShapeEquivalence_id {X : Type u} [EnrichedCategory SSet.{w} X]
    (π : EnrichedFunctor SSet.{w} SSet.{w} X) {t : X}
    (ht : ∀ d : X, IsWeakEquivalence (toUnit (d ⟶[SSet.{w}] t))) :
    (EnrichedFunctor.id SSet.{w} X).IsShapeEquivalence π ht := fun _ _ =>
  isWeakEquivalence_of_isIso (𝟙 _)

/-- Non-instance: on `S` (`π^* = id`, final `Δ⁰`), the functor constant at the point is not a
shape equivalence: at `K = ∅` it maps `Map(Δ⁰, ∅) = ∅` to `Map(Δ⁰, Δ⁰) = Δ⁰`. -/
theorem not_isShapeEquivalence_constPoint :
    ¬ constPoint.{w}.IsShapeEquivalence (EnrichedFunctor.id SSet.{w} SSet.{w})
      isFinal_stdSimplex_zero := by
  intro h
  obtain ⟨v⟩ := nonempty_of_isWeakEquivalence _ (h emptySSet)
    ((eId SSet.{w} (Δ[0] : SSet.{w})).app _ pt)
  exact PEmpty.elim (((eHomEquiv SSet.{w} (X := (Δ[0] : SSet.{w})) (Y := emptySSet)).symm
    ((unitHomEquiv _).symm v)).app _ (yonedaEquiv (𝟙 _)))

section Initial

variable {X : TopCat.{u}}

instance (P : ObjectProperty (Opens X)) (a b : P.FullSubcategory) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => P.ι.map_injective (Subsingleton.elim _ _)⟩

variable (X) in
/-- The initial sheaf `W_{↓⊥}`: `V ↦ N{W ≤ ⊥ | V ≤ W}`. -/
noncomputable abbrev initialSheaf : X.Presheaf SSet.{u} :=
  TopCat.Presheaf.sieveWeight X (Set.Iic ⊥)

/-- The nerve of a full subposet of opens below `⊥` has one simplex in each degree. -/
theorem subsingleton_nerve_bot (P : ObjectProperty (Opens X)) (hP : ∀ W, P W → W ≤ ⊥)
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((nerve P.FullSubcategory).obj n) := by
  have hC : ∀ c c' : P.FullSubcategory, c = c' := fun ⟨c, hc⟩ ⟨c', hc'⟩ => by
    obtain rfl := le_bot_iff.1 (hP c hc)
    obtain rfl := le_bot_iff.1 (hP c' hc')
    rfl
  exact ⟨fun a b => CategoryTheory.Functor.ext (fun _ => hC _ _)
    (fun _ _ _ => Subsingleton.elim _ _)⟩

theorem subsingleton_initialSheaf (V : (Opens X)ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((initialSheaf X).obj V).obj n) :=
  subsingleton_nerve_bot _ (fun _ hW => hW.1) n

/-- `Map(A, G)` has subsingleton simplices if every `Map(A(V), G(V))` does. -/
theorem subsingleton_enrichedHom (A G : X.Presheaf SSet.{u})
    (h : ∀ V n, Subsingleton ((EnrichedCategory.Hom (V := SSet.{u}) (A.obj V) (G.obj V)).obj n))
    (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((enrichedHom SSet.{u} A G).obj n) := by
  induction n using Opposite.rec with | op n =>
  refine ⟨fun a b => yonedaEquiv.symm.injective (end_.hom_ext fun j => ?_)⟩
  exact hom_ext_of_subsingleton (h j) _ _

/-- A vertex of `Map(A, G)` from a natural transformation. -/
noncomputable def vertexOfHom {A G : X.Presheaf SSet.{u}} (τ : A ⟶ G) :
    (enrichedHom SSet.{u} A G) _⦋0⦌ :=
  unitHomEquiv _ (homEquiv SSet.{u} τ)

/-- A natural transformation from a vertex of `Map(A, G)`. -/
noncomputable def homOfVertex {A G : X.Presheaf SSet.{u}} (v : (enrichedHom SSet.{u} A G) _⦋0⦌) :
    A ⟶ G :=
  (homEquiv SSet.{u}).symm ((unitHomEquiv _).symm v)

/-- A map `W_S ⟶ W_{↓⊥}` exists when `S ⊆ Iic ⊥`. -/
noncomputable def toInitial {S : Set (Opens X)} (hS : S ⊆ Set.Iic ⊥) :
    TopCat.Presheaf.sieveWeight X S ⟶ initialSheaf X where
  app _ := nerveMap (ObjectProperty.ιOfLE fun _ hW => ⟨hS hW.1, hW.2⟩)

/-- A map `W_S ⟶ W_{↓⊥}` forces every member of `S` below `⊥`. -/
theorem le_bot_of_hom {S : Set (Opens X)} (τ : TopCat.Presheaf.sieveWeight X S ⟶ initialSheaf X)
    {W : Opens X} (hW : W ∈ S) : W ≤ ⊥ :=
  let s : ((TopCat.Presheaf.sieveWeight X S).obj (op W)) _⦋0⦌ := nerveEquiv.symm
    (⟨W, hW, le_rfl⟩ : ObjectProperty.FullSubcategory fun W' : Opens X => W' ∈ S ∧ W ≤ W')
  let w : ObjectProperty.FullSubcategory fun W' : Opens X => W' ∈ Set.Iic ⊥ ∧ W ≤ W' :=
    nerveEquiv ((τ.app (op W)).app _ s)
  w.2.2.trans (Set.mem_Iic.1 w.2.1)

/-- `W_{↓⊥}` is a sheaf. -/
theorem isHomotopySheaf_initialSheaf : TopCat.Presheaf.IsHomotopySheaf (initialSheaf X) := by
  refine ⟨fun U => kanComplex_of_subsingleton (subsingleton_initialSheaf U), ?_⟩
  intro U R hR _ hcov
  refine isWeakEquivalence_of_subsingleton _
    (subsingleton_enrichedHom _ _ fun V => subsingleton_eHom (subsingleton_initialSheaf V))
    (subsingleton_enrichedHom _ _ fun V => subsingleton_eHom (subsingleton_initialSheaf V))
    fun ⟨v⟩ => ?_
  have hU : U ≤ ⊥ := SetLike.le_def.2 fun x hx => by
    have hx' : x ∈ (U : Set X) := hx
    rw [← hcov] at hx'
    obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.1 hx'
    exact SetLike.le_def.1 (le_bot_of_hom (homOfVertex v) hW) hxW
  exact ⟨vertexOfHom (toInitial fun _ hW => (Set.mem_Iic.1 hW).trans hU)⟩

/-- `W_∅` has no simplices, so `Map(W_∅, G)` is a point. -/
theorem isEmpty_sieveWeight_empty (V : (Opens X)ᵒᵖ) :
    IsEmpty (((TopCat.Presheaf.sieveWeight X ∅).obj V) _⦋0⦌) :=
  ⟨fun x => (Set.mem_empty_iff_false _).1 (nerveEquiv x).2.1⟩

/-- The map `W_∅ ⟶ G`. -/
noncomputable def fromEmptyWeight (G : X.Presheaf SSet.{u}) :
    TopCat.Presheaf.sieveWeight X ∅ ⟶ G where
  app V := fromIsEmpty (isEmpty_sieveWeight_empty V) _
  naturality V _ _ := by ext n x; exact ((isEmpty_sieveWeight_empty V).false (vertexOf x)).elim

variable (X) in
/-- `W_{↓⊥}` is the constant sheaf `π^* ∅`: `Map(W_{↓⊥}, G) ≃ Map(W_∅, G) = *` by the
descent of `G` along the empty sieve on `⊥`. -/
noncomputable def initialConstantSheaf : TopCat.Presheaf.ConstantSheaf X emptySSet.{u} where
  sheaf := initialSheaf X
  isHomotopySheaf := isHomotopySheaf_initialSheaf
  unit := fromEmpty _
  isUniversal G hG := isWeakEquivalence_of_point
    (hG.2 ⊥ ∅ (Set.empty_subset _) isLowerSet_empty (by simp)) _
    (subsingleton_enrichedHom _ _ fun V =>
      subsingleton_eHom_of_isEmpty (isEmpty_sieveWeight_empty V))
    (subsingleton_eHom_of_isEmpty ⟨fun x => PEmpty.elim x⟩)
    (vertexOfHom (fromEmptyWeight G))
    ((unitHomEquiv _) (eHomEquiv SSet.{u} (fromEmpty _)))

/-- The comparison `W_{↓⊥} → f_* W_{↓⊥}` for `f : X ⟶ Y`. -/
noncomputable def initialComparison {X Y : TopCat.{u}} (f : X ⟶ Y) :
    initialSheaf Y ⟶ (TopCat.Presheaf.pushforward SSet.{u} f).obj (initialSheaf X) where
  app V := nerveMap
    { obj W := ⟨⊥, Set.mem_Iic.2 le_rfl, SetLike.le_def.2 fun x (hx : f x ∈ V.unop) =>
        absurd (SetLike.le_def.1 (W.2.2.trans (Set.mem_Iic.1 W.2.1)) hx) (by simp)⟩
      map _ := 𝟙 _ }
  naturality _ _ _ := hom_ext_of_subsingleton (subsingleton_initialSheaf _) _ _

end Initial

section Terminal

variable {X : TopCat.{u}}

/-- `Map(const K, G) ≅ Map(K, G(⊤))`, since `op ⊤` is initial in `(Opens X)ᵒᵖ`: the inverse
restricts along `V ≤ ⊤`. -/
noncomputable def constHomIso (K : SSet.{u}) (G : X.Presheaf SSet.{u}) :
    enrichedHom SSet.{u} ((Functor.const _).obj K : X.Presheaf SSet.{u}) G ≅
      EnrichedCategory.Hom (V := SSet.{u}) K (G.obj (op ⊤)) where
  hom := enrichedHomπ SSet.{u} _ G (op ⊤)
  inv := end_.lift (fun V => eHomWhiskerLeft SSet.{u} K (G.map (homOfLE le_top).op))
    fun i j f => by
      change eHomWhiskerLeft SSet.{u} K _ ≫ eHomWhiskerLeft SSet.{u} K (G.map f) =
        eHomWhiskerLeft SSet.{u} K _ ≫ eHomWhiskerRight SSet.{u} (𝟙 K) (G.obj j)
      rw [eHomWhiskerRight_id, Category.comp_id, ← eHomWhiskerLeft_comp, ← G.map_comp]
      rfl
  hom_inv_id := end_.hom_ext fun j => by
    rw [Category.assoc, Category.id_comp]
    erw [end_.lift_π]
    have := enrichedHom_condition SSet.{u} ((Functor.const _).obj K : X.Presheaf SSet.{u}) G
      (homOfLE (le_top : j.unop ≤ ⊤)).op
    dsimp at this
    rw [eHomWhiskerRight_id, Category.comp_id] at this
    exact this
  inv_hom_id := by
    erw [end_.lift_π]
    rw [show (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op = 𝟙 _ from rfl, G.map_id,
      eHomWhiskerLeft_id]

variable (X) in
/-- The terminal presheaf, constant at the point `Δ[0]`. -/
noncomputable abbrev terminalSheaf : X.Presheaf SSet.{u} := (Functor.const _).obj Δ[0]

/-- The terminal presheaf is a sheaf (every `Map(W, Δ[0])` is a point). -/
theorem isHomotopySheaf_terminalSheaf :
    TopCat.Presheaf.IsHomotopySheaf (terminalSheaf X) := by
  refine ⟨fun _ => kanComplex_stdSimplex_zero, fun U R hR _ _ => ?_⟩
  refine isWeakEquivalence_of_subsingleton _
    (subsingleton_enrichedHom _ _ fun _ => subsingleton_eHom subsingleton_stdSimplex_zero)
    (subsingleton_enrichedHom _ _ fun _ => subsingleton_eHom subsingleton_stdSimplex_zero)
    fun _ => ⟨vertexOfHom
      { app _ := stdSimplex.isTerminalObj₀.from _
        naturality _ _ _ := hom_ext_of_subsingleton subsingleton_stdSimplex_zero _ _ }⟩

variable (X) in
/-- The constant sheaf `π^* Δ⁰` at the point on a space `X`: the terminal presheaf, with unit the
identity; `Map(π^* Δ⁰, G) ≅ Map(Δ⁰, Γ(X, G))` for every presheaf `G`. -/
noncomputable def pointConstantSheaf : TopCat.Presheaf.ConstantSheaf X (Δ[0] : SSet.{u}) where
  sheaf := terminalSheaf X
  isHomotopySheaf := isHomotopySheaf_terminalSheaf
  unit := 𝟙 _
  isUniversal G _ := by
    have e : enrichedHomπ SSet.{u} (terminalSheaf X) G (op ⊤) ≫
        eHomWhiskerRight SSet.{u} (𝟙 _) (G.obj (op ⊤)) = (constHomIso _ G).hom := by
      rw [eHomWhiskerRight_id]; exact Category.comp_id _
    exact e ▸ isWeakEquivalence_of_isIso (constHomIso _ G).hom

/-- The constant sheaf `π^* Δ⁰` on the real line `ℝ`: its terminal sheaf, the sheaf of spaces
`U ↦ Δ⁰`, with `Γ(ℝ, π^* Δ⁰) = Δ⁰`. -/
noncomputable def realPointConstantSheaf :
    TopCat.Presheaf.ConstantSheaf (TopCat.of ℝ) (Δ[0] : SSet.{0}) :=
  pointConstantSheaf (TopCat.of ℝ)

end Terminal

/-- Characterisation: a shape equivalence `f : X → Y` with `Y` nonempty has `X` nonempty (`π_0` of
the shape is detected at `K = ∅`, where `Γ(X, π^* ∅)` is a point iff `X = ∅`). -/
theorem nonempty_of_isShapeEquivalence {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : TopCat.IsShapeEquivalence f) (y : Y) : Nonempty X := by
  by_contra hX
  have hφ := hf emptySSet (initialConstantSheaf Y) (initialConstantSheaf X) (initialComparison f)
    (by ext n x; exact PEmpty.elim x)
  obtain ⟨v⟩ := nonempty_of_isWeakEquivalence _ hφ
    (nerveEquiv.symm ⟨⊥, Set.mem_Iic.2 le_rfl, SetLike.le_def.2 fun x _ => (hX ⟨x⟩).elim⟩)
  have h := (nerveEquiv v).2.2.trans (Set.mem_Iic.1 (nerveEquiv v).2.1)
  exact absurd (SetLike.le_def.1 h (show y ∈ (⊤ : Opens Y) from trivial)) (by simp)

/-- Non-instance: no map from an empty space to a nonempty space (e.g. `∅ → *`) is a shape
equivalence. -/
theorem not_isShapeEquivalence_of_isEmpty {X Y : TopCat.{u}} [IsEmpty X] (y : Y) (f : X ⟶ Y) :
    ¬ TopCat.IsShapeEquivalence f := fun hf =>
  (nonempty_of_isShapeEquivalence hf y).elim fun x => isEmptyElim x

/-- Degenerate case: over the empty space every hypercomplete sheaf on `∅ × ℝ` is foliated (the
fibre condition is over no points). -/
theorem isFoliated_of_isEmpty {X : TopCat.{0}} [IsEmpty X]
    (F : (TopCat.of (X × ℝ)).Presheaf SSet.{0}) (hF : TopCat.Presheaf.IsHypercomplete F) :
    TopCat.Presheaf.IsFoliated F :=
  ⟨hF, fun x => isEmptyElim x⟩

/-- Characterisation: the initial sheaf `W_{↓⊥}` (`(-1)`-truncated) is hypercomplete: it is local
for stalkwise weak equivalences, though not for every map of sheaves. -/
theorem isHypercomplete_initialSheaf {X : TopCat.{u}} :
    TopCat.Presheaf.IsHypercomplete (initialSheaf X) := by
  refine ⟨isHomotopySheaf_initialSheaf, ?_⟩
  intro A B g _ _ _ _ hg
  refine isWeakEquivalence_of_subsingleton _
    (subsingleton_enrichedHom _ _ fun V => subsingleton_eHom (subsingleton_initialSheaf V))
    (subsingleton_enrichedHom _ _ fun V => subsingleton_eHom (subsingleton_initialSheaf V))
    fun ⟨v⟩ => ?_
  have hA : ∀ (U : Opens X) (a : (A.obj (op U)) _⦋0⦌), U ≤ ⊥ := fun U a =>
    let w := nerveEquiv (((homOfVertex v).app (op U)).app _ a)
    w.2.2.trans (Set.mem_Iic.1 w.2.1)
  have hB : ∀ (V : Opens X) (b : (B.obj (op V)) _⦋0⦌), V ≤ ⊥ := fun V b =>
    SetLike.le_def.2 fun x hx => by
      let e : (TopCat.Presheaf.stalkFunctor SSet.{u} x).obj A ⟶ emptySSet :=
        colimit.desc ((OpenNhds.inclusion x).op ⋙ A) ⟨emptySSet,
          { app U := fromIsEmpty ⟨fun a => absurd (SetLike.le_def.1 (hA _ a) (unop U).2)
              (by simp)⟩ _
            naturality U _ _ := by
              ext n a; exact absurd (SetLike.le_def.1 (hA _ (vertexOf a)) (unop U).2) (by simp) }⟩
      obtain ⟨a⟩ := nonempty_of_isWeakEquivalence _ (hg x) ((B.germ V x hx).app _ b)
      exact PEmpty.elim (e.app _ a)
  exact ⟨vertexOfHom
    { app V := toSubsingleton (subsingleton_initialSheaf V) fun b =>
        nerveEquiv.symm ⟨⊥, Set.mem_Iic.2 le_rfl, hB _ b⟩
      naturality _ _ _ := hom_ext_of_subsingleton (subsingleton_initialSheaf _) _ _ }⟩

/-- The empty presheaf `U ↦ ∅` (not a sheaf: it is empty on `⊥`). -/
noncomputable abbrev emptyPresheaf (X : TopCat.{u}) : X.Presheaf SSet.{u} :=
  (Functor.const _).obj emptySSet

/-- A sheaf has a vertex over `⊥` (descent along the empty sieve). -/
theorem vertex_bot_of_sheaf {X : TopCat.{u}} {A : X.Presheaf SSet.{u}}
    (hA : TopCat.Presheaf.IsHomotopySheaf A) : Nonempty ((A.obj (op ⊥)) _⦋0⦌) := by
  obtain ⟨v⟩ := nonempty_of_isWeakEquivalence _
    (hA.2 ⊥ ∅ (Set.empty_subset _) isLowerSet_empty (by simp)) (vertexOfHom (fromEmptyWeight A))
  exact ⟨((homOfVertex v).app (op ⊥)).app _
    (nerveEquiv.symm ⟨⊥, Set.mem_Iic.2 le_rfl, le_rfl⟩)⟩

/-- The empty presheaf is not a sheaf. -/
theorem not_isHomotopySheaf_emptyPresheaf {X : TopCat.{u}} :
    ¬ TopCat.Presheaf.IsHomotopySheaf (emptyPresheaf X) := fun h =>
  (vertex_bot_of_sheaf h).elim fun a => PEmpty.elim a

/-- Characterisation: a hypercomplete presheaf is a sheaf. -/
theorem isHomotopySheaf_of_isHypercomplete {X : TopCat.{u}} {F : X.Presheaf SSet.{u}}
    (hF : TopCat.Presheaf.IsHypercomplete F) : TopCat.Presheaf.IsHomotopySheaf F :=
  hF.1

/-- Non-instance: the empty presheaf on `X × ℝ` is not foliated, for every `X` (it is not a sheaf,
though it is local for every map of sheaves and its fibres map to `π^* ∅`). -/
theorem not_isFoliated_emptyPresheaf (X : TopCat.{0}) :
    ¬ TopCat.Presheaf.IsFoliated (emptyPresheaf (TopCat.of (X × ℝ))) := fun h =>
  not_isHomotopySheaf_emptyPresheaf h.1.1

/-- The terminal sheaf is hypercomplete (every `Map(B, U ↦ Δ⁰)` is a point). -/
theorem isHypercomplete_terminalSheaf {X : TopCat.{u}} :
    TopCat.Presheaf.IsHypercomplete (terminalSheaf X) := by
  refine ⟨isHomotopySheaf_terminalSheaf, fun A B g _ _ _ _ _ => ?_⟩
  refine isWeakEquivalence_of_subsingleton _
    (subsingleton_enrichedHom _ _ fun _ => subsingleton_eHom subsingleton_stdSimplex_zero)
    (subsingleton_enrichedHom _ _ fun _ => subsingleton_eHom subsingleton_stdSimplex_zero)
    fun _ => ⟨vertexOfHom
      { app _ := stdSimplex.isTerminalObj₀.from _
        naturality _ _ _ := hom_ext_of_subsingleton subsingleton_stdSimplex_zero _ _ }⟩

/-- The terminal presheaf `U ↦ Δ⁰` (the presheaf represented by `⊤`) is projectively
cofibrant: a map to `Q` is a vertex of `Q(⊤)`, which lifts along a trivial fibration at `⊤`. -/
theorem isProjectivelyCofibrant_terminalSheaf {X : TopCat.{u}} :
    TopCat.Presheaf.IsProjectivelyCofibrant (terminalSheaf X) := by
  intro P Q p hp a
  have := hp (op ⊤) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (show Mono _ from inferInstance)
  have sq : CommSq (Subcomplex.isInitialBot.to (P.obj (op ⊤)))
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (p.app (op ⊤)) (a.app (op ⊤)) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨{ app V := sq.lift ≫ P.map (homOfLE le_top).op
            naturality V W f := ?_ }, ?_⟩
  · change 𝟙 _ ≫ _ = _
    rw [Category.id_comp, Category.assoc, ← P.map_comp]
    rfl
  · refine NatTrans.ext (funext fun V => ?_)
    change (sq.lift ≫ P.map _) ≫ p.app V = a.app V
    rw [Category.assoc, p.naturality, ← Category.assoc, sq.fac_right, ← a.naturality]
    exact Category.id_comp _

/-- The comparison `U ↦ Δ⁰` on `X × ℝ` into `i_{x*}` of `U ↦ Δ⁰` on `ℝ`. -/
noncomputable def terminalFiberComparison {X : TopCat.{0}} (x : X) :
    terminalSheaf (TopCat.of (X × ℝ)) ⟶ (TopCat.Presheaf.pushforward SSet.{0}
      (TopCat.Presheaf.fiberInclusion X x)).obj (terminalSheaf (TopCat.of ℝ)) where
  app _ := 𝟙 _

/-- Characterisation (through the fibre clause): over every `X`, nonempty or not, the terminal
sheaf `U ↦ Δ⁰` on `X × ℝ` is foliated; its fibre at each `x` is the constant sheaf `π^* Δ⁰`, with
`Map(π^* Δ⁰, H) ≅ Map(Δ⁰, H(ℝ)) ≅ Map(U ↦ Δ⁰, i_{x*} H)`. -/
theorem isFoliated_terminalSheaf (X : TopCat.{0}) :
    TopCat.Presheaf.IsFoliated (terminalSheaf (TopCat.of (X × ℝ))) := by
  refine ⟨isHypercomplete_terminalSheaf, fun x => ⟨Δ[0], inferInstance,
    pointConstantSheaf (TopCat.of ℝ), terminalSheaf _, 𝟙 _, isProjectivelyCofibrant_terminalSheaf,
    fun _ => MorphismProperty.rlp_of_isIso _ _, terminalFiberComparison x, fun H _ => ?_⟩⟩
  let i := TopCat.Presheaf.fiberInclusion X x
  have h2 : ((λ_ _).inv ≫ homEquiv SSet.{0} (terminalFiberComparison x) ▷ _ ≫
      enrichedComp SSet.{0} _ _ ((Opens.map i).op ⋙ H)) = 𝟙 _ :=
    enriched_id_comp SSet.{0} _ _
  have h1 : precompEnrichedHom SSet.{0} (terminalSheaf (TopCat.of ℝ)) H (Opens.map i).op ≫
      (constHomIso (X := TopCat.of (X × ℝ)) Δ[0] ((Opens.map i).op ⋙ H)).hom =
      (constHomIso (X := TopCat.of ℝ) Δ[0] H).hom := by
    dsimp only [constHomIso]; erw [end_.lift_π, Category.comp_id]; rfl
  have e : (precompEnrichedHom SSet.{0} (terminalSheaf (TopCat.of ℝ)) H (Opens.map i).op ≫
      (λ_ _).inv ≫ homEquiv SSet.{0} (terminalFiberComparison x) ▷ _ ≫
        enrichedComp SSet.{0} _ _ _) =
      ((constHomIso (X := TopCat.of ℝ) Δ[0] H) ≪≫
        (constHomIso (X := TopCat.of (X × ℝ)) Δ[0] ((Opens.map i).op ⋙ H)).symm).hom := by
    refine (Iso.eq_comp_inv _).2 (Eq.trans ?_ h1)
    exact congrArg (· ≫ _) ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _))
  have hw := isWeakEquivalence_of_isIso ((constHomIso (X := TopCat.of ℝ) Δ[0] H) ≪≫
    (constHomIso (X := TopCat.of (X × ℝ)) Δ[0] ((Opens.map i).op ⋙ H)).symm).hom
  exact (congrArg SSet.IsWeakEquivalence e).mpr hw

/-- Example: the terminal sheaf on `pt × ℝ` is foliated (a foliated sheaf over a nonempty space). -/
theorem isFoliated_terminalSheaf_punit :
    TopCat.Presheaf.IsFoliated (terminalSheaf (TopCat.of ((TopCat.of PUnit.{1}) × ℝ))) :=
  isFoliated_terminalSheaf (TopCat.of PUnit)

section Subterminal

variable {X : TopCat.{u}}

/-- The subterminal sheaf `χ_U = W_{{U}}`: one simplex in each degree on opens inside `U`,
empty elsewhere. -/
noncomputable abbrev subterminalSheaf (U : Opens X) : X.Presheaf SSet.{u} :=
  TopCat.Presheaf.sieveWeight X {U}

theorem subsingleton_subterminalSheaf (U : Opens X) (V : (Opens X)ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((subterminalSheaf U).obj V).obj n) := by
  have hC : ∀ c c' : ObjectProperty.FullSubcategory
      (fun W : Opens X => W ∈ ({U} : Set (Opens X)) ∧ V.unop ≤ W), c = c' :=
    fun ⟨c, hc⟩ ⟨c', hc'⟩ => by
      obtain rfl : c = U := hc.1
      obtain rfl : c' = c := hc'.1
      rfl
  exact ⟨fun a b => CategoryTheory.Functor.ext (fun _ => hC _ _)
    (fun _ _ _ => Subsingleton.elim _ _)⟩

/-- A vertex of `χ_U(V)` forces `V ≤ U`. -/
theorem le_of_subterminalSheaf {U : Opens X} {V : (Opens X)ᵒᵖ}
    (a : ((subterminalSheaf U).obj V) _⦋0⦌) : V.unop ≤ U :=
  let w := nerveEquiv a
  w.2.1 ▸ w.2.2

/-- The vertex of `χ_U(V)` for `V ≤ U`. -/
noncomputable def subterminalVertex {U : Opens X} {V : (Opens X)ᵒᵖ} (h : V.unop ≤ U) :
    ((subterminalSheaf U).obj V) _⦋0⦌ :=
  nerveEquiv.symm ⟨U, rfl, h⟩

/-- The map into `χ_U` from a presheaf supported in `U`. -/
noncomputable def toSubterminal {A : X.Presheaf SSet.{u}} (U : Opens X)
    (hA : ∀ V (_ : (A.obj V) _⦋0⦌), V.unop ≤ U) : A ⟶ subterminalSheaf U where
  app V := toSubsingleton (subsingleton_subterminalSheaf U V) fun a => subterminalVertex (hA V a)
  naturality _ _ _ := hom_ext_of_subsingleton (subsingleton_subterminalSheaf U _) _ _

/-- `χ_U` is a sheaf. -/
theorem isHomotopySheaf_subterminalSheaf (U : Opens X) :
    TopCat.Presheaf.IsHomotopySheaf (subterminalSheaf U) := by
  refine ⟨fun V => kanComplex_of_subsingleton (subsingleton_subterminalSheaf U V), ?_⟩
  intro U' R hR _ hcov
  refine isWeakEquivalence_of_subsingleton _
    (subsingleton_enrichedHom _ _ fun V => subsingleton_eHom (subsingleton_subterminalSheaf U V))
    (subsingleton_enrichedHom _ _ fun V => subsingleton_eHom (subsingleton_subterminalSheaf U V))
    fun ⟨v⟩ => ?_
  have hU : U' ≤ U := SetLike.le_def.2 fun x hx => by
    have hx' : x ∈ (U' : Set X) := hx
    rw [← hcov] at hx'
    obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.1 hx'
    have hWU : W ≤ U := le_of_subterminalSheaf (V := op W) (((homOfVertex v).app (op W)).app _
      (nerveEquiv.symm ⟨W, hW, le_rfl⟩))
    exact SetLike.le_def.1 hWU hxW
  exact ⟨vertexOfHom (toSubterminal U fun V a =>
    let w := nerveEquiv a
    w.2.2.trans ((Set.mem_Iic.1 w.2.1).trans hU))⟩

/-- Characterisation: the subterminal sheaf `χ_U` is hypercomplete. -/
theorem isHypercomplete_subterminalSheaf (U : Opens X) :
    TopCat.Presheaf.IsHypercomplete (subterminalSheaf U) := by
  refine ⟨isHomotopySheaf_subterminalSheaf U, ?_⟩
  intro A B g _ _ _ _ hg
  refine isWeakEquivalence_of_subsingleton _
    (subsingleton_enrichedHom _ _ fun V => subsingleton_eHom (subsingleton_subterminalSheaf U V))
    (subsingleton_enrichedHom _ _ fun V => subsingleton_eHom (subsingleton_subterminalSheaf U V))
    fun ⟨v⟩ => ?_
  have hA : ∀ (W : Opens X) (a : (A.obj (op W)) _⦋0⦌), W ≤ U := fun W a =>
    le_of_subterminalSheaf (((homOfVertex v).app (op W)).app _ a)
  have hB : ∀ (V : (Opens X)ᵒᵖ) (b : (B.obj V) _⦋0⦌), V.unop ≤ U := fun V b =>
    SetLike.le_def.2 fun x hx => by
      by_contra hxU
      let e : (TopCat.Presheaf.stalkFunctor SSet.{u} x).obj A ⟶ emptySSet :=
        colimit.desc ((OpenNhds.inclusion x).op ⋙ A) ⟨emptySSet,
          { app W := fromIsEmpty ⟨fun a => hxU (SetLike.le_def.1 (hA _ a) (unop W).2)⟩ _
            naturality W _ _ := by
              ext n a; exact (hxU (SetLike.le_def.1 (hA _ (vertexOf a)) (unop W).2)).elim }⟩
      obtain ⟨a⟩ := nonempty_of_isWeakEquivalence _ (hg x) ((B.germ V.unop x hx).app _ b)
      exact PEmpty.elim (e.app _ a)
  exact ⟨vertexOfHom (toSubterminal U hB)⟩

end Subterminal

/-- The open half-line `(0, ∞)` of `ℝ`. -/
def posHalfLine : Opens (TopCat.of ℝ) := ⟨Set.Ioi 0, isOpen_Ioi⟩

/-- The open `pt × (0, ∞)` of `pt × ℝ`. -/
def posHalfPlane : Opens (TopCat.of ((TopCat.of PUnit.{1}) × ℝ)) :=
  ⟨Prod.snd ⁻¹' Set.Ioi 0, isOpen_Ioi.preimage continuous_snd⟩

/-- Example: `χ_U` on `pt × ℝ`, `U = pt × (0, ∞)`, is hypercomplete. -/
theorem isHypercomplete_subterminalSheaf_posHalfPlane :
    TopCat.Presheaf.IsHypercomplete (subterminalSheaf posHalfPlane) :=
  isHypercomplete_subterminalSheaf _

/-- Non-instance (the fibre clause): `χ_U` on `pt × ℝ`, `U = pt × (0, ∞)`, is not foliated, although
it is hypercomplete: its fibre `χ_{(0,∞)}` on `ℝ` is not constant. At `K = ∅` the test sheaf
`H = W_{↓⊥}` gives `Map(π^* ∅, H)` a vertex and `Map(F', i_* H)` none; at a `K` with a vertex the
test sheaf `H = χ_{(0,∞)}` gives `Map(π^* K, H) ≃ Map(K, ∅)` no vertex and `Map(F', i_* H)` one
(kills M12). -/
theorem not_isFoliated_subterminalSheaf_posHalfPlane :
    ¬ TopCat.Presheaf.IsFoliated (subterminalSheaf posHalfPlane) := by
  rintro ⟨-, h⟩
  obtain ⟨K, _, c, F', q, -, hq, ε, hH⟩ := h PUnit.unit
  let i := TopCat.Presheaf.fiberInclusion (TopCat.of PUnit.{1}) PUnit.unit
  have := hq (op posHalfPlane) (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι
    (show Mono _ from inferInstance)
  have sq : CommSq (Subcomplex.isInitialBot.to (F'.obj (op posHalfPlane)))
      (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (q.app (op posHalfPlane))
      (yonedaEquiv.symm (subterminalVertex (V := op posHalfPlane) le_rfl)) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let a : (F'.obj (op posHalfPlane)) _⦋0⦌ := yonedaEquiv sq.lift
  by_cases hK : Nonempty (K _⦋0⦌)
  · obtain ⟨k⟩ := hK
    let H : (TopCat.of ℝ).Presheaf SSet.{0} := subterminalSheaf posHalfLine
    let τ : F' ⟶ (TopCat.Presheaf.pushforward SSet.{0} i).obj H :=
      { app V := toSubsingleton (subsingleton_subterminalSheaf _ _) fun b =>
          subterminalVertex (V := op ((Opens.map i).obj V.unop))
            (((Opens.map i).monotone (le_of_subterminalSheaf ((q.app V).app _ b))).trans
              (SetLike.le_def.2 fun _ h => h))
        naturality _ _ _ := hom_ext_of_subsingleton (subsingleton_subterminalSheaf _ _) _ _ }
    obtain ⟨v⟩ := nonempty_of_isWeakEquivalence _ (hH H (isHomotopySheaf_subterminalSheaf _))
      (vertexOfHom τ)
    let w := (enrichedHomπ SSet.{0} c.sheaf H (op ⊤) ≫
      eHomWhiskerRight SSet.{0} c.unit (H.obj (op ⊤))).app _ v
    have h0 := le_of_subterminalSheaf
      (((eHomEquiv SSet.{0}).symm ((unitHomEquiv _).symm w)).app _ k)
    exact lt_irrefl (0 : ℝ)
      (SetLike.le_def.1 h0 (show (0 : ℝ) ∈ (⊤ : Opens (TopCat.of ℝ)) from trivial))
  · have hK' : IsEmpty (K _⦋0⦌) := not_nonempty_iff.1 hK
    let H : (TopCat.of ℝ).Presheaf SSet.{0} := initialSheaf (TopCat.of ℝ)
    obtain ⟨v⟩ := nonempty_of_isWeakEquivalence _ (c.isUniversal H isHomotopySheaf_initialSheaf)
      ((unitHomEquiv _) (eHomEquiv SSet.{0} (fromIsEmpty hK' _)))
    let w := (precompEnrichedHom SSet.{0} c.sheaf H (Opens.map i).op ≫ (λ_ _).inv ≫
        homEquiv SSet.{0} ε ▷ _ ≫ enrichedComp SSet.{0} _ _ _).app _ v
    let b := nerveEquiv (((homOfVertex w).app (op posHalfPlane)).app _ a)
    have h0 : (Opens.map i).obj posHalfPlane ≤ ⊥ := b.2.2.trans (Set.mem_Iic.1 b.2.1)
    exact absurd (SetLike.le_def.1 h0 (show (1 : ℝ) ∈ (Opens.map i).obj posHalfPlane from
      Set.mem_Ioi.2 zero_lt_one)) (by simp)

/-- The realization of the empty simplicial set maps to the empty space. -/
noncomputable def realizeEmpty : SSet.toTop.obj emptySSet.{u} ⟶ TopCat.of PEmpty.{u + 1} :=
  (sSetTopAdj.homEquiv _ _).symm (fromEmpty _)

/-- Maps into the empty space agree. -/
theorem hom_ext_empty {A : TopCat.{u}} (a b : A ⟶ TopCat.of PEmpty.{u + 1}) : a = b := by
  ext x; exact PEmpty.elim (a x)

/-- `Sing T` has no vertex if `T` maps to the empty space. -/
theorem isEmpty_toSSet {T : TopCat.{u}} (e : T ⟶ TopCat.of PEmpty.{u + 1}) :
    IsEmpty ((TopCat.toSSet.obj T) _⦋0⦌) :=
  ⟨fun v => PEmpty.elim ((sSetTopAdj.counit.app T ≫ e) (vertexPoint v))⟩

/-- Degenerate case: `F` of the empty presheaf is empty (the homotopy coend of `∅ × U`). -/
theorem isEmpty_singularExtension_empty (X : TopCat.{u}) :
    IsEmpty ((TopCat.Presheaf.singularExtension
      ((Functor.const _).obj emptySSet.{u} : X.Presheaf SSet.{u})) _⦋0⦌) := by
  unfold TopCat.Presheaf.singularExtension TopCat.hocolim TopCat.coendTensor
  exact isEmpty_toSSet (coend.desc (fun _ => fst _ _ ≫ fst _ _ ≫ realizeEmpty)
    fun _ _ _ => hom_ext_empty _ _)

/-- Degenerate case: on the empty space `F` is empty on every presheaf (every open `U` is empty). -/
theorem isEmpty_singularExtension_of_isEmpty (X : TopCat.{u}) [IsEmpty X]
    (G : X.Presheaf SSet.{u}) : IsEmpty ((TopCat.Presheaf.singularExtension G) _⦋0⦌) := by
  unfold TopCat.Presheaf.singularExtension TopCat.hocolim TopCat.coendTensor
  exact isEmpty_toSSet (coend.desc (fun _ => fst _ _ ≫ snd _ _ ≫
    TopCat.ofHom ⟨fun x => isEmptyElim x.1, ⟨fun _ _ => by
      convert isOpen_empty; ext x; exact isEmptyElim x.1⟩⟩)
    fun _ _ _ => hom_ext_empty _ _)

/-- A coend of spaces is nonempty if one of its components is. -/
theorem nonempty_coend {J : Type*} [Category J] (F : Jᵒᵖ ⥤ J ⥤ TopCat.{u}) [HasCoend F]
    (j : J) (p : (F.obj (op j)).obj j) : Nonempty (coend F : TopCat.{u}) :=
  ⟨coend.ι F j p⟩

/-- Characterisation (kills M10): on a nonempty space `X`, `F` of the terminal presheaf `U ↦ Δ⁰`
has a vertex: the homotopy coend receives `|Δ⁰| × X × |N((⊤ ⊆ ⊤)↓)|` at the twisted arrow
`⊤ ⊆ ⊤` (`F(U ↦ Δ⁰) ≃ Sing X`). A constantly empty functor has none. -/
theorem nonempty_singularExtension_terminalSheaf (X : TopCat.{u}) [h : Nonempty X] :
    Nonempty ((TopCat.Presheaf.singularExtension (terminalSheaf X)) _⦋0⦌) := by
  unfold TopCat.Presheaf.singularExtension TopCat.hocolim TopCat.coendTensor
  let j : TopCat.Presheaf.TwistedOpens X := ⟨(op ⊤, ⊤), le_rfl⟩
  obtain ⟨x⟩ := h
  refine Nonempty.map (fun c => (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ c)) ?_
  apply nonempty_coend _ j
  dsimp
  refine ((SSet.vertexPoint (yonedaEquiv (𝟙 _)), ⟨x, trivial⟩), SSet.vertexPoint ?_)
  exact ⟨nerveEquiv.symm (op (Under.mk (𝟙 j)))⟩

/-- Characterisation (kills M13): `F` of the non-constant representable `j ⊥ = W_{↓⊥}` is
`Sing ∅ = ∅`, on every space `X`. Each term `|G(U)| × V` at a twisted arrow `V ⊆ U` is empty:
`W_{↓⊥}(U)` is empty unless `U = ⊥`, and then `V = ∅`. Under the reversed variance `|G(V)| × U`
the pair `(⊥ ⊆ ⊤)` gives a vertex on every nonempty `X`. -/
theorem isEmpty_singularExtension_initialSheaf (X : TopCat.{u}) :
    IsEmpty ((TopCat.Presheaf.singularExtension
      (TopCat.Presheaf.sieveWeight X (Set.Iic ⊥))) _⦋0⦌) := by
  unfold TopCat.Presheaf.singularExtension TopCat.hocolim TopCat.coendTensor
  refine isEmpty_toSSet (coend.desc (fun j => Classical.choice ?_) fun _ _ _ => hom_ext_empty _ _)
  by_cases h : IsEmpty (((initialSheaf X).obj j.1.1) _⦋0⦌)
  · exact ⟨fst _ _ ≫ fst _ _ ≫ SSet.toTop.map (fromIsEmpty h emptySSet) ≫ realizeEmpty⟩
  · obtain ⟨a⟩ := not_isEmpty_iff.1 h
    have hV : j.1.2 ≤ ⊥ := j.2.trans ((nerveEquiv a).2.2.trans (nerveEquiv a).2.1)
    exact ⟨fst _ _ ≫ snd _ _ ≫ TopCat.ofHom ⟨fun x => (hV x.2).elim, continuous_empty_function _⟩⟩

/-- Characterisation: `F` is a functor whose object map is `singularExtension`. -/
theorem singularExtensionFunctor_obj {X : TopCat.{u}} (G : X.Presheaf SSet.{u}) :
    (TopCat.Presheaf.singularExtensionFunctor X).obj G = TopCat.Presheaf.singularExtension G :=
  rfl

/-- Characterisation: on a map `τ : G ⟶ G'`, `F` is `Sing` of the map of homotopy coends induced by
`|τ_U| × V`. -/
theorem singularExtensionFunctor_map {X : TopCat.{u}} {G G' : X.Presheaf SSet.{u}} (τ : G ⟶ G') :
    (TopCat.Presheaf.singularExtensionFunctor X).map τ = TopCat.toSSet.map (coend.map
      (Functor.whiskerLeft _ (Functor.whiskerLeft _ ((Functor.whiskeringLeft _ _ _).map
        (Functor.whiskerLeft (ObjectProperty.ι _) (Functor.whiskerRight
          (NatTrans.prod (Functor.whiskerRight τ SSet.toTop) (𝟙 (Opens.toTopCat X)))
          (tensor TopCat.{u}))))))) :=
  rfl

/-- The constant maps `Z ⟶ Map(A, Z)`. -/
noncomputable def constEHom (A Z : SSet.{w}) : Z ⟶ EnrichedCategory.Hom (V := SSet.{w}) A Z where
  app n := ↾fun z => { app c f := ↾fun _ => Z.map f z, naturality := by intros; ext; simp }
  naturality n m g := by
    ext z; apply Functor.functorHom_ext; intro c f; ext a
    exact (Functor.map_comp_apply Z g f z).symm

/-- Evaluation `Map(A, Z) ⟶ Z` at a vertex of `A`. -/
noncomputable def evalEHom {A : SSet.{w}} (hA : ∀ n, Subsingleton (A.obj n)) (a : A _⦋0⦌)
    (Z : SSet.{w}) : EnrichedCategory.Hom (V := SSet.{w}) A Z ⟶ Z where
  app n := ↾fun x => x.app n (𝟙 n) (A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op a)
  naturality n m g := by
    ext x
    have h := congrArg (fun k => k (A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op a))
      (congrArg ConcreteCategory.hom (x.naturality g (𝟙 n)))
    change (x.app m (g ≫ 𝟙 m)) (A.map (SimplexCategory.const m.unop ⦋0⦌ 0).op a) =
      Z.map g ((x.app n (𝟙 n)) (A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op a))
    rw [(hA m).elim (A.map (SimplexCategory.const m.unop ⦋0⦌ 0).op a)
      (A.map g (A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op a))]
    refine Eq.trans ?_ h
    simp

theorem constEHom_evalEHom {A : SSet.{w}} (hA : ∀ n, Subsingleton (A.obj n)) (a : A _⦋0⦌)
    (Z : SSet.{w}) : constEHom A Z ≫ evalEHom hA a Z = 𝟙 Z := by
  ext n z
  change Z.map (𝟙 n) z = z
  simp

theorem constEHom_whiskerLeft (A : SSet.{w}) {Z Z' : SSet.{w}} (g : Z ⟶ Z') :
    constEHom A Z ≫ eHomWhiskerLeft SSet.{w} A g = g ≫ constEHom A Z' := by
  ext n z; apply Functor.functorHom_ext; intro c f; ext a
  exact NatTrans.naturality_apply g f z

theorem constEHom_whiskerRight {A A' : SSet.{w}} (h : A' ⟶ A) (Z : SSet.{w}) :
    constEHom A Z ≫ eHomWhiskerRight SSet.{w} h Z = constEHom A' Z := by
  ext n z; apply Functor.functorHom_ext; intro c f; ext a
  rfl

/-- A retract of a weakly contractible simplicial set is weakly contractible. -/
theorem isWeakEquivalence_toUnit_of_retract {Z M : SSet.{w}} (e : Z ⟶ M) (r : M ⟶ Z)
    (h : e ≫ r = 𝟙 Z) (hM : IsWeakEquivalence (toUnit M)) : IsWeakEquivalence (toUnit Z) := by
  intro L _
  refine ⟨fun g => ?_, fun k k' hk => (hM L).2 k k' ?_⟩
  · obtain ⟨k, hk⟩ := (hM L).1 (r ≫ g)
    refine ⟨k, ?_⟩
    have := eqvGen_precomp e hk
    rwa [← Category.assoc, toUnit_unique (e ≫ toUnit M) (toUnit Z), ← Category.assoc, h,
      Category.id_comp] at this
  · have := eqvGen_precomp r hk
    rwa [← Category.assoc, ← Category.assoc, toUnit_unique (r ≫ toUnit Z) (toUnit M)] at this

/-- A map between weakly contractible simplicial sets is a weak equivalence. -/
theorem isWeakEquivalence_of_toUnit {A B : SSet.{w}} (f : A ⟶ B)
    (hA : IsWeakEquivalence (toUnit A)) (hB : IsWeakEquivalence (toUnit B)) :
    IsWeakEquivalence f := by
  intro L _
  have hf : f ≫ toUnit B = toUnit A := toUnit_unique _ _
  refine ⟨fun g => ?_, fun h h' hh => ?_⟩
  · obtain ⟨k, hk⟩ := (hA L).1 g
    exact ⟨toUnit B ≫ k, by rwa [← Category.assoc, hf]⟩
  · obtain ⟨k, hk⟩ := (hB L).1 h
    obtain ⟨k', hk'⟩ := (hB L).1 h'
    have e1 := eqvGen_precomp f hk
    have e2 := eqvGen_precomp f hk'
    rw [← Category.assoc, hf] at e1 e2
    have hkk := (hA L).2 k k' (Relation.EqvGen.trans _ _ _ e1
      (Relation.EqvGen.trans _ _ _ hh (Relation.EqvGen.symm _ _ e2)))
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hk)
      (Relation.EqvGen.trans _ _ _ (eqvGen_precomp (toUnit B) hkk) hk')

/-- `W_{↓⊤}(⊤)` is the nerve of a one-object poset. -/
theorem subsingleton_sieveWeight_top {Z : TopCat.{u}} (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((TopCat.Presheaf.sieveWeight Z (Set.Iic ⊤)).obj (op ⊤)).obj n) := by
  have hC : ∀ c c' : ObjectProperty.FullSubcategory
      (fun W : Opens Z => W ∈ Set.Iic ⊤ ∧ (op (⊤ : Opens Z)).unop ≤ W), c = c' :=
    fun ⟨c, hc⟩ ⟨c', hc'⟩ => by
      obtain rfl := top_le_iff.1 hc.2
      obtain rfl := top_le_iff.1 hc'.2
      rfl
  exact ⟨fun a b => CategoryTheory.Functor.ext (fun _ => hC _ _)
    (fun _ _ _ => Subsingleton.elim _ _)⟩

/-- Global sections `G(⊤) ⟶ Map(W_{↓⊤}, G)`, as constant families. -/
noncomputable def topToWeightHom {Z : TopCat.{u}} (G : Z.Presheaf SSet.{u}) :
    G.obj (op ⊤) ⟶ enrichedHom SSet.{u} (TopCat.Presheaf.sieveWeight Z (Set.Iic ⊤)) G :=
  end_.lift (fun V => G.map (homOfLE le_top).op ≫ constEHom _ _) fun i j f => by
    change (G.map _ ≫ constEHom _ _) ≫ eHomWhiskerLeft SSet.{u} _ (G.map f) =
      (G.map _ ≫ constEHom _ _) ≫ eHomWhiskerRight SSet.{u}
        ((TopCat.Presheaf.sieveWeight Z (Set.Iic ⊤)).map f) _
    rw [Category.assoc, Category.assoc, constEHom_whiskerLeft, constEHom_whiskerRight,
      ← Category.assoc, ← G.map_comp]
    rfl

/-- Evaluation `Map(W_{↓⊤}, G) ⟶ G(⊤)` at `⊤`. -/
noncomputable def weightHomToTop {Z : TopCat.{u}} (G : Z.Presheaf SSet.{u}) :
    enrichedHom SSet.{u} (TopCat.Presheaf.sieveWeight Z (Set.Iic ⊤)) G ⟶ G.obj (op ⊤) :=
  enrichedHomπ SSet.{u} _ G (op ⊤) ≫ evalEHom subsingleton_sieveWeight_top
    (nerveEquiv.symm ⟨⊤, Set.mem_Iic.2 le_rfl, le_rfl⟩) _

theorem topToWeightHom_weightHomToTop {Z : TopCat.{u}} (G : Z.Presheaf SSet.{u}) :
    topToWeightHom G ≫ weightHomToTop G = 𝟙 _ := by
  dsimp only [topToWeightHom, weightHomToTop]
  rw [← Category.assoc]; erw [end_.lift_π]
  have h' : G.map (homOfLE (le_top : (⊤ : Opens Z) ≤ ⊤)).op = 𝟙 _ :=
    (congrArg G.map (Subsingleton.elim _ _)).trans (G.map_id _)
  exact (Category.assoc _ _ _).trans ((congrArg (· ≫ _) h').trans ((Category.id_comp _).trans
    (constEHom_evalEHom _ _ _)))

/-- On an empty space, the global sections of a sheaf are weakly contractible (the empty
sieve covers `⊤`). -/
theorem isWeakEquivalence_toUnit_top_of_isEmpty {Z : TopCat.{u}} [IsEmpty Z]
    {G : Z.Presheaf SSet.{u}} (hG : TopCat.Presheaf.IsHomotopySheaf G) :
    IsWeakEquivalence (toUnit (G.obj (op ⊤))) := by
  have hd := hG.2 ⊤ ∅ (Set.empty_subset _) isLowerSet_empty
    (by simp; exact (Set.univ_eq_empty_iff.2 inferInstance).symm)
  exact isWeakEquivalence_toUnit_of_retract _ _ (topToWeightHom_weightHomToTop G)
    (isWeakEquivalence_of_point hd _
      (subsingleton_enrichedHom _ _ fun V =>
        subsingleton_eHom_of_isEmpty (isEmpty_sieveWeight_empty V))
      subsingleton_unit (vertexOfHom (fromEmptyWeight G)) pt)

/-- Characterisation: every map between empty spaces (e.g. the identity of `∅`) is a shape
equivalence; both sides of every comparison are weakly contractible. -/
theorem isShapeEquivalence_of_isEmpty {X Y : TopCat.{u}} [IsEmpty X] [IsEmpty Y] (f : X ⟶ Y) :
    TopCat.IsShapeEquivalence f := fun _ _ cY cX _ _ =>
  isWeakEquivalence_of_toUnit _ (isWeakEquivalence_toUnit_top_of_isEmpty cY.isHomotopySheaf)
    (isWeakEquivalence_toUnit_top_of_isEmpty (Z := X) (G := cX.sheaf) cX.isHomotopySheaf)

/-- Degenerate case (kills M3): every empty space has singular shape (`|Sing X| = ∅`). -/
theorem hasSingularShape_of_isEmpty (X : TopCat.{u}) [IsEmpty X] : TopCat.HasSingularShape X :=
  have : IsEmpty ((𝟭 TopCat.{u}).obj X) := inferInstanceAs (IsEmpty X)
  have : IsEmpty ((TopCat.toSSet ⋙ SSet.toTop).obj X) :=
    ⟨fun x => isEmptyElim (sSetTopAdj.counit.app X x)⟩
  isShapeEquivalence_of_isEmpty (X := (TopCat.toSSet ⋙ SSet.toTop).obj X)
    (Y := (𝟭 TopCat.{u}).obj X) _

/-- Degenerate case (kills M3): the empty space has singular shape. -/
theorem hasSingularShape_empty : TopCat.HasSingularShape (TopCat.of PEmpty.{u + 1}) :=
  hasSingularShape_of_isEmpty _

/-- Postcomposition preserves the homotopy relation. -/
theorem eqvGen_postcomp {A B K : SSet.{w}} (k : B ⟶ K) {a b : A ⟶ B}
    (h : Relation.EqvGen (fun a b : A ⟶ B ↦ Nonempty (SSet.Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : A ⟶ K ↦ Nonempty (SSet.Homotopy a b)) (a ≫ k) (b ≫ k) := by
  induction h with
  | rel a b r =>
    obtain ⟨H⟩ := r
    exact Relation.EqvGen.rel _ _ ⟨RelativeMorphism.Homotopy.postcomp H
      (RelativeMorphism.botEquiv.symm k) (Subcomplex.isInitialBot.hom_ext _ _)⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A homotopy equivalence is a weak equivalence. -/
theorem isWeakEquivalence_of_homotopyEquiv {A B : SSet.{w}} (f : A ⟶ B) (g : B ⟶ A)
    (h₁ : Relation.EqvGen (fun a b : A ⟶ A ↦ Nonempty (SSet.Homotopy a b)) (f ≫ g) (𝟙 A))
    (h₂ : Relation.EqvGen (fun a b : B ⟶ B ↦ Nonempty (SSet.Homotopy a b)) (g ≫ f) (𝟙 B)) :
    IsWeakEquivalence f := by
  intro L _
  refine ⟨fun a => ⟨g ≫ a, ?_⟩, fun h h' hh => ?_⟩
  · simpa only [Category.assoc, Category.id_comp] using eqvGen_postcomp a h₁
  · have e1 := eqvGen_postcomp h h₂
    have e2 := eqvGen_postcomp h' h₂
    have e3 := eqvGen_precomp g hh
    simp only [Category.assoc, Category.id_comp] at e1 e2 e3
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ e1)
      (Relation.EqvGen.trans _ _ _ e3 e2)

/-- Vertices joined by a zigzag of edges. -/
def Conn (S : SSet.{w}) : S _⦋0⦌ → S _⦋0⦌ → Prop :=
  Relation.EqvGen fun x y => ∃ e : S _⦋1⦌, S.δ 1 e = x ∧ S.δ 0 e = y

theorem conn_map {S T : SSet.{w}} (g : S ⟶ T) {x y : S _⦋0⦌} (h : Conn S x y) :
    Conn T (g.app _ x) (g.app _ y) := by
  induction h with
  | rel x y r =>
    obtain ⟨e, rfl, rfl⟩ := r
    exact Relation.EqvGen.rel _ _ ⟨g.app _ e,
      (NatTrans.naturality_apply g (SimplexCategory.δ 1).op e).symm,
      (NatTrans.naturality_apply g (SimplexCategory.δ 0).op e).symm⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem conn_vertex {S : SSet.{w}} {n : ℕ} (σ : S _⦋n⦌) (j : Fin (n + 1)) :
    Conn S (S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op σ) := by
  have e1 : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.mkOfLe 0 j (Fin.zero_le j) =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _; rfl))
  have e0 : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.mkOfLe 0 j (Fin.zero_le j) =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ j :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _; rfl))
  refine Relation.EqvGen.rel _ _
    ⟨S.map (SimplexCategory.mkOfLe 0 j (Fin.zero_le j)).op σ, ?_, ?_⟩
  · change S.map _ (S.map _ σ) = _
    rw [← Functor.map_comp_apply, ← op_comp, e1]
  · change S.map _ (S.map _ σ) = _
    rw [← Functor.map_comp_apply, ← op_comp, e0]

theorem vertexOf_zero {S : SSet.{w}} (v : S _⦋0⦌) : vertexOf v = v := by
  unfold vertexOf
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ from
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      Subsingleton.elim (α := Fin 1) _ _))]
  simp

theorem conn_vertexOf_map {S : SSet.{w}} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (σ : S.obj n) :
    Conn S (vertexOf σ) (vertexOf (S.map θ σ)) := by
  induction n using Opposite.rec with | op n =>
  obtain ⟨n⟩ := n
  have : vertexOf (S.map θ σ) =
      S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.unop.toOrderHom 0)).op σ := by
    unfold vertexOf
    rw [← Functor.map_comp_apply]
    congr 2
  rw [this]
  exact conn_vertex σ _

/-- The discrete simplicial set on `ULift Prop`. -/
def Disc : SSet.{w} := (Functor.const _).obj (ULift.{w} Prop)

/-- The map to `Disc` constant at `P`. -/
def constDisc (S : SSet.{w}) (P : Prop) : S ⟶ Disc.{w} where
  app _ := ↾fun _ => ULift.up P

theorem disc_app {n : SimplexCategory} (g : stdSimplex.obj n ⟶ Disc.{w})
    {m : SimplexCategoryᵒᵖ} (x : (stdSimplex.obj n).obj m) : g.app m x = yonedaEquiv g := by
  have e : x = (stdSimplex.obj n).map (stdSimplex.objEquiv x).op
      (stdSimplex.objEquiv.symm (𝟙 n)) := by
    rw [stdSimplex.map_objEquiv_symm]; simp
  rw [e, NatTrans.naturality_apply]
  rfl

theorem disc_val_comp {m n : SimplexCategory} (f : stdSimplex.obj m ⟶ stdSimplex.obj n)
    (g : stdSimplex.obj n ⟶ Disc.{w}) : yonedaEquiv (f ≫ g) = yonedaEquiv g := by
  rw [yonedaEquiv_comp, disc_app]

instance kanComplex_disc : KanComplex Disc.{w} := by
  rw [KanComplex.iff]
  intro n i f hf
  have key : ∀ j k (hj : j ≠ i) (hk : k ≠ i), yonedaEquiv (f j hj) = yonedaEquiv (f k hk) := by
    intro j k hj hk
    cases n with
    | zero => obtain rfl : j = k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
              rfl
    | succ n =>
      rcases lt_trichotomy j k with h | rfl | h
      · have := congrArg yonedaEquiv (hf j k hj hk h)
        rwa [disc_val_comp, disc_val_comp] at this
      · rfl
      · have := congrArg yonedaEquiv (hf k j hk hj h)
        rw [disc_val_comp, disc_val_comp] at this; exact this.symm
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ≠ i := ⟨i.succAbove 0, Fin.succAbove_ne i 0⟩
  refine ⟨constDisc _ (yonedaEquiv (f j₀ hj₀)).down, fun j hj => ?_⟩
  ext m x
  exact ((disc_app (f j hj) x).trans (key j j₀ hj hj₀)).symm

/-- The characteristic map of the component of `t`. -/
def charMap (S : SSet.{w}) (t : S _⦋0⦌) : S ⟶ Disc.{w} where
  app _ := ↾fun σ => ULift.up (Conn S (vertexOf σ) t)
  naturality n m θ := by
    ext σ
    change ULift.up (Conn S (vertexOf (S.map θ σ)) t) = ULift.up (Conn S (vertexOf σ) t)
    have h := conn_vertexOf_map θ σ
    exact congrArg ULift.up (propext ⟨fun h' => Relation.EqvGen.trans _ _ _ h h',
      fun h' => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h'⟩)

theorem charMap_app (S : SSet.{w}) (t v : S _⦋0⦌) :
    ((charMap S t).app _ v).down = Conn S v t := by
  change Conn S (vertexOf v) t = _
  rw [vertexOf_zero]

theorem disc_ext {S : SSet.{w}} {a b : S ⟶ Disc.{w}} (h : ∀ v : S _⦋0⦌, a.app _ v = b.app _ v) :
    a = b := by
  ext n σ
  have ha := NatTrans.naturality_apply a (SimplexCategory.const ⦋0⦌ n.unop 0).op σ
  have hb := NatTrans.naturality_apply b (SimplexCategory.const ⦋0⦌ n.unop 0).op σ
  exact ha.symm.trans ((h _).trans hb)

theorem eq_of_homotopy_disc {S : SSet.{w}} {a b : S ⟶ Disc.{w}} (H : SSet.Homotopy a b) :
    a = b := by
  refine disc_ext fun v => ?_
  let e : (S ⊗ Δ[1] : SSet.{w}) _⦋1⦌ :=
    (S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v, stdSimplex.objEquiv.symm (𝟙 _))
  have h1 := NatTrans.naturality_apply H.h (SimplexCategory.δ (1 : Fin 2)).op e
  have h0 := NatTrans.naturality_apply H.h (SimplexCategory.δ (0 : Fin 2)).op e
  have hS : ∀ i : Fin 2, S.map (SimplexCategory.δ i).op (S.map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) = v := fun i => by
    rw [← Functor.map_comp_apply, ← op_comp,
      show (SimplexCategory.δ i ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = 𝟙 _ from
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
          Subsingleton.elim (α := Fin 1) _ _))]
    simp
  have hv0 : (ι₀ : S ⟶ S ⊗ Δ[1]).app _ v = (S ⊗ Δ[1]).map (SimplexCategory.δ 1).op e :=
    Prod.ext (hS 1).symm (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _; rfl))))
  have hv1 : (ι₁ : S ⟶ S ⊗ Δ[1]).app _ v = (S ⊗ Δ[1]).map (SimplexCategory.δ 0).op e :=
    Prod.ext (hS 0).symm (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _; rfl))))
  have e0 : (ι₀ ≫ H.h).app _ v = a.app _ v := congrArg (fun g => g.app _ v) H.h₀
  have e1 : (ι₁ ≫ H.h).app _ v = b.app _ v := congrArg (fun g => g.app _ v) H.h₁
  exact e0.symm.trans ((congrArg (H.h.app _) hv0).trans (h1.trans (h0.symm.trans
    ((congrArg (H.h.app _) hv1).symm.trans e1))))

theorem eq_of_eqvGen_disc {S : SSet.{w}} {a b : S ⟶ Disc.{w}}
    (h : Relation.EqvGen (fun a b : S ⟶ Disc.{w} ↦ Nonempty (SSet.Homotopy a b)) a b) : a = b := by
  induction h with
  | rel a b r => exact eq_of_homotopy_disc r.some
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem disc_conn {S : SSet.{w}} (g : S ⟶ Disc.{w}) {x y : S _⦋0⦌} (h : Conn S x y) :
    g.app _ x = g.app _ y := by
  induction h with
  | rel x y r =>
    obtain ⟨e, rfl, rfl⟩ := r
    exact (NatTrans.naturality_apply g (SimplexCategory.δ 1).op e).trans
      (NatTrans.naturality_apply g (SimplexCategory.δ 0).op e).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A weak equivalence is surjective on connected components. -/
theorem exists_conn_of_isWeakEquivalence {A B : SSet.{w}} {f : A ⟶ B} (hf : IsWeakEquivalence f)
    (b : B _⦋0⦌) : ∃ a, Conn B (f.app _ a) b := by
  by_contra hb
  simp only [not_exists] at hb
  have e : f ≫ charMap B b = f ≫ constDisc B False := disc_ext fun a => by
    change ULift.up (Conn B (vertexOf (f.app _ a)) b) = ULift.up False
    rw [vertexOf_zero]; exact congrArg ULift.up (propext ⟨hb a, False.elim⟩)
  have h := eq_of_eqvGen_disc ((hf Disc).2 (charMap B b) (constDisc B False)
    (by rw [e]; exact Relation.EqvGen.refl _))
  have h1 := (charMap_app B b b).mpr (Relation.EqvGen.refl _)
  rw [h] at h1
  exact h1

/-- A weak equivalence is injective on connected components. -/
theorem conn_of_isWeakEquivalence {A B : SSet.{w}} {f : A ⟶ B} (hf : IsWeakEquivalence f)
    {a a' : A _⦋0⦌} (h : Conn B (f.app _ a) (f.app _ a')) : Conn A a a' := by
  obtain ⟨k, hk⟩ := (hf Disc).1 (charMap A a')
  have hk' := eq_of_eqvGen_disc hk
  have h1 := (charMap_app A a' a').mpr (Relation.EqvGen.refl _)
  rw [← charMap_app, ← hk']
  rw [← hk'] at h1
  change (k.app _ (f.app _ a)).down
  rw [disc_conn k h]
  exact h1

/-- The vertex of `Map(A, B)` of a map `A ⟶ B`. -/
noncomputable abbrev vtx {A B : SSet.{w}} (f : A ⟶ B) :
    (EnrichedCategory.Hom (V := SSet.{w}) A B) _⦋0⦌ :=
  unitHomEquiv _ (eHomEquiv SSet.{w} f)

/-- Maps into `⦋0⦌` agree. -/
theorem hom_zero_ext {x : SimplexCategory} (f g : x ⟶ ⦋0⦌) : f = g :=
  SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))

/-- The map of a vertex of `Map(P, Q)`. -/
def natOfVertex {P Q : SSet.{w}} (v : (P.functorHom Q) _⦋0⦌) : P ⟶ Q where
  app c := v.app c (SimplexCategory.const c.unop ⦋0⦌ 0).op
  naturality c c' θ := by
    refine Eq.trans ?_ (v.naturality θ (SimplexCategory.const c.unop ⦋0⦌ 0).op)
    congr 2

theorem natOfVertex_vtx {P Q : SSet.{w}} (f : P ⟶ Q) : natOfVertex (vtx f) = f := rfl

/-- An edge of `Map(P, Q)` is a homotopy between the maps of its endpoints. -/
noncomputable def homotopyOfEdge {P Q : SSet.{w}} (e : (P.functorHom Q) _⦋1⦌) :
    SSet.Homotopy (natOfVertex (SimplicialObject.δ (C := Type w) (P.functorHom Q) 1 e))
      (natOfVertex (SimplicialObject.δ (C := Type w) (P.functorHom Q) 0 e)) where
  h :=
    { app c := ↾fun x => e.app c (stdSimplex.objEquiv x.2).op x.1
      naturality c c' θ := by
        ext ⟨p, s⟩
        exact ConcreteCategory.congr_hom (e.naturality θ (stdSimplex.objEquiv s).op) p }
  h₀ := by
    ext c p
    exact congrArg (fun a => e.app c a p) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => rfl))))
  h₁ := by
    ext c p
    exact congrArg (fun a => e.app c a p) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => rfl))))
  rel := by
    ext c ⟨⟨x, hx⟩, _⟩
    simp at hx

theorem eqvGen_of_conn {P Q : SSet.{w}} {x y : (P.functorHom Q) _⦋0⦌}
    (h : Conn (P.functorHom Q) x y) :
    Relation.EqvGen (fun a b : P ⟶ Q ↦ Nonempty (SSet.Homotopy a b)) (natOfVertex x)
      (natOfVertex y) := by
  induction h with
  | rel x y r =>
    obtain ⟨e, rfl, rfl⟩ := r
    exact Relation.EqvGen.rel _ _ ⟨homotopyOfEdge e⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem whiskerRight_vtx {A B Z : SSet.{w}} (u : A ⟶ B) (f : B ⟶ Z) :
    (eHomWhiskerRight SSet.{w} u Z).app _ (vtx f) = vtx (u ≫ f) :=
  Functor.functorHom_ext fun _ _ => by ext; rfl

theorem whiskerLeft_vtx {A B Z : SSet.{w}} (f : A ⟶ B) (g : B ⟶ Z) :
    (eHomWhiskerLeft SSet.{w} A g).app _ (vtx f) = vtx (f ≫ g) :=
  Functor.functorHom_ext fun _ _ => by ext; rfl

section Comparison

variable {X : TopCat.{u}}

theorem π_vertexOfHom {A G : X.Presheaf SSet.{u}} (α : A ⟶ G) (j : (Opens X)ᵒᵖ) :
    (enrichedHomπ SSet.{u} A G j).app _ (vertexOfHom α) = vtx (α.app j) :=
  congrArg (unitHomEquiv _) (homEquiv_apply_π SSet.{u} α j)

theorem vertexOfHom_homOfVertex {A G : X.Presheaf SSet.{u}}
    (v : (enrichedHom SSet.{u} A G) _⦋0⦌) : vertexOfHom (homOfVertex v) = v := by
  simp [vertexOfHom, homOfVertex]

theorem universal_vertexOfHom {K : SSet.{u}} (c : TopCat.Presheaf.ConstantSheaf X K)
    {G : X.Presheaf SSet.{u}} (ψ : c.sheaf ⟶ G) :
    (enrichedHomπ SSet.{u} c.sheaf G (op ⊤) ≫
      eHomWhiskerRight SSet.{u} c.unit (G.obj (op ⊤))).app _ (vertexOfHom ψ) =
      vtx (c.unit ≫ ψ.app (op ⊤)) := by
  change (eHomWhiskerRight SSet.{u} c.unit _).app _
    ((enrichedHomπ SSet.{u} c.sheaf G (op ⊤)).app _ (vertexOfHom ψ)) = _
  rw [π_vertexOfHom, whiskerRight_vtx]

/-- Two maps out of a constant sheaf are homotopic on global sections when they agree on the
unit up to homotopy. -/
theorem eqvGen_of_universal {K : SSet.{u}} (c : TopCat.Presheaf.ConstantSheaf X K)
    {G : X.Presheaf SSet.{u}} (hG : TopCat.Presheaf.IsHomotopySheaf G) (ψ ψ' : c.sheaf ⟶ G)
    (h : Conn _ (vtx (c.unit ≫ ψ.app (op ⊤))) (vtx (c.unit ≫ ψ'.app (op ⊤)))) :
    Relation.EqvGen (fun a b ↦ Nonempty (SSet.Homotopy a b)) (ψ.app (op ⊤)) (ψ'.app (op ⊤)) := by
  rw [← universal_vertexOfHom, ← universal_vertexOfHom] at h
  have h' := conn_map (enrichedHomπ SSet.{u} c.sheaf G (op ⊤))
    (conn_of_isWeakEquivalence (c.isUniversal G hG) h)
  rw [π_vertexOfHom, π_vertexOfHom] at h'
  exact eqvGen_of_conn h'

/-- A comparison of two constant sheaves at `K` under `K` is a weak equivalence on global
sections. -/
theorem isWeakEquivalence_of_constantSheaf {K : SSet.{u}}
    (c₁ c₂ : TopCat.Presheaf.ConstantSheaf X K) (φ : c₁.sheaf ⟶ c₂.sheaf)
    (hφ : c₁.unit ≫ φ.app (op ⊤) = c₂.unit) : IsWeakEquivalence (φ.app (op ⊤)) := by
  obtain ⟨v, hv⟩ := exists_conn_of_isWeakEquivalence (c₂.isUniversal _ c₁.isHomotopySheaf)
    (vtx c₁.unit)
  rw [← vertexOfHom_homOfVertex v, universal_vertexOfHom] at hv
  set ψ := homOfVertex v
  refine isWeakEquivalence_of_homotopyEquiv _ (ψ.app (op ⊤)) ?_ ?_
  · have h1 : Conn _ (vtx (c₁.unit ≫ (φ ≫ ψ).app (op ⊤)))
        (vtx (c₁.unit ≫ NatTrans.app (𝟙 c₁.sheaf) (op ⊤))) := by
      change Conn _ (vtx (c₁.unit ≫ φ.app (op ⊤) ≫ ψ.app (op ⊤))) (vtx (c₁.unit ≫ 𝟙 _))
      rw [← Category.assoc, hφ, Category.comp_id]
      exact hv
    exact eqvGen_of_universal c₁ c₁.isHomotopySheaf (φ ≫ ψ) (𝟙 _) h1
  · have h2 := conn_map (eHomWhiskerLeft SSet.{u} K (φ.app (op ⊤))) hv
    rw [whiskerLeft_vtx, whiskerLeft_vtx, hφ] at h2
    have h1 : Conn _ (vtx (c₂.unit ≫ (ψ ≫ φ).app (op ⊤)))
        (vtx (c₂.unit ≫ NatTrans.app (𝟙 c₂.sheaf) (op ⊤))) := by
      change Conn _ (vtx (c₂.unit ≫ ψ.app (op ⊤) ≫ φ.app (op ⊤))) (vtx (c₂.unit ≫ 𝟙 _))
      rw [Category.comp_id, ← Category.assoc]
      exact h2
    exact eqvGen_of_universal c₂ c₂.isHomotopySheaf (ψ ≫ φ) (𝟙 _) h1

end Comparison

theorem isShapeEquivalence_topCat_id (X : TopCat.{u}) : TopCat.IsShapeEquivalence (𝟙 X) := by
  intro K _ cY cX φ hφ
  have e : cX.sheaf.map (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op = 𝟙 _ :=
    (congrArg cX.sheaf.map (Subsingleton.elim _ _)).trans (cX.sheaf.map_id _)
  exact isWeakEquivalence_of_constantSheaf cY cX φ
    (hφ.trans ((congrArg (cX.unit ≫ ·) e).trans (Category.comp_id _)))

/-- If `u` and `u ≫ φ` are weak equivalences, so is `φ`. -/
theorem isWeakEquivalence_of_comp_left {A B C : SSet.{w}} {u : A ⟶ B} {φ : B ⟶ C}
    (hu : IsWeakEquivalence u) (h : IsWeakEquivalence (u ≫ φ)) : IsWeakEquivalence φ := by
  intro Z _
  refine ⟨fun g => ?_, fun k k' hk => (h Z).2 k k' ?_⟩
  · obtain ⟨k, hk⟩ := (h Z).1 (u ≫ g)
    exact ⟨k, (hu Z).2 _ _ (by simpa only [Category.assoc] using hk)⟩
  · simpa only [Category.assoc] using eqvGen_precomp u hk

theorem vtx_natOfVertex {P Q : SSet.{w}} (v : (P.functorHom Q) _⦋0⦌) : vtx (natOfVertex v) = v :=
  Functor.functorHom_ext fun c a => by
    change v.app c (SimplexCategory.const c.unop ⦋0⦌ 0).op = v.app c a
    exact congrArg (v.app c) (Quiver.Hom.unop_inj (hom_zero_ext _ _))

/-- A homotopy `a ≃ b` is an edge of `Map(P, Q)` from `a` to `b`. -/
noncomputable def edgeOfHomotopy {P Q : SSet.{w}} {a b : P ⟶ Q} (H : SSet.Homotopy a b) :
    (P.functorHom Q) _⦋1⦌ where
  app c f := ↾fun p => H.h.app c
    (show (P ⊗ Δ[1] : SSet.{w}).obj c from (p, stdSimplex.objEquiv.symm f.unop))
  naturality {c d} θ f := by
    ext p
    change H.h.app d (P.map θ p, _) = Q.map θ (H.h.app c (p, stdSimplex.objEquiv.symm f.unop))
    refine Eq.trans ?_ (NatTrans.naturality_apply H.h θ
      (show (P ⊗ Δ[1] : SSet.{w}).obj c from (p, stdSimplex.objEquiv.symm f.unop)))
    congr 1
    all_goals first
      | rfl
      | exact Prod.ext rfl (stdSimplex.map_objEquiv_symm _ _).symm
      | exact Prod.ext rfl (stdSimplex.map_objEquiv_symm _ _)

theorem conn_of_homotopy {P Q : SSet.{w}} {a b : P ⟶ Q} (H : SSet.Homotopy a b) :
    Conn (P.functorHom Q) (vtx a) (vtx b) := by
  refine Relation.EqvGen.rel _ _ ⟨edgeOfHomotopy H, ?_, ?_⟩
  · refine Functor.functorHom_ext fun c f => ?_
    obtain rfl : f = (SimplexCategory.const c.unop ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj (hom_zero_ext _ _)
    ext p
    refine Eq.trans ?_ (congrArg (fun g => g.app c p) H.h₀)
    change H.h.app c _ = H.h.app c ((ι₀ : P ⟶ P ⊗ Δ[1]).app c p)
    congr 1
  · refine Functor.functorHom_ext fun c f => ?_
    obtain rfl : f = (SimplexCategory.const c.unop ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj (hom_zero_ext _ _)
    ext p
    refine Eq.trans ?_ (congrArg (fun g => g.app c p) H.h₁)
    change H.h.app c _ = H.h.app c ((ι₁ : P ⟶ P ⊗ Δ[1]).app c p)
    congr 1

theorem conn_of_eqvGen {P Q : SSet.{w}} {a b : P ⟶ Q}
    (h : Relation.EqvGen (fun a b : P ⟶ Q ↦ Nonempty (SSet.Homotopy a b)) a b) :
    Conn (P.functorHom Q) (vtx a) (vtx b) := by
  induction h with
  | rel a b r => exact conn_of_homotopy r.some
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- `u : K ⟶ C` is a weak equivalence if, for every Kan `Z`, restriction along `u` of
mapping spaces into some `W ≅ Z` is one. -/
theorem isWeakEquivalence_of_eHom {K C : SSet.{w}} (u : K ⟶ C)
    (h : ∀ (Z : SSet.{w}) [KanComplex Z], ∃ (W : SSet.{w}) (_ : Z ≅ W),
      IsWeakEquivalence (eHomWhiskerRight SSet.{w} u W)) : IsWeakEquivalence u := by
  intro Z _
  obtain ⟨W, e, hW⟩ := h Z
  refine ⟨fun g => ?_, fun k k' hk => ?_⟩
  · obtain ⟨a, ha⟩ := exists_conn_of_isWeakEquivalence hW (vtx (g ≫ e.hom))
    rw [← vtx_natOfVertex a, whiskerRight_vtx] at ha
    refine ⟨natOfVertex a ≫ e.inv, ?_⟩
    simpa only [natOfVertex_vtx, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      eqvGen_postcomp e.inv (eqvGen_of_conn ha)
  · have h1 := conn_of_eqvGen (eqvGen_postcomp e.hom hk)
    simp only [Category.assoc] at h1
    rw [← whiskerRight_vtx u (k ≫ e.hom), ← whiskerRight_vtx u (k' ≫ e.hom)] at h1
    simpa only [natOfVertex_vtx, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      eqvGen_postcomp e.inv (eqvGen_of_conn (conn_of_isWeakEquivalence hW h1))

theorem constEHom_evalEHom' {A : SSet.{w}} (hA : ∀ n, Subsingleton (A.obj n)) (a : A _⦋0⦌)
    (Z : SSet.{w}) : evalEHom hA a Z ≫ constEHom A Z = 𝟙 _ := by
  ext n x
  apply Functor.functorHom_ext
  intro c f
  ext p
  have h := congrArg (fun k => k (A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op a))
    (congrArg ConcreteCategory.hom (x.naturality f (𝟙 n)))
  change Z.map f (x.app n (𝟙 n) (A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op a)) = x.app c f p
  refine h.symm.trans ?_
  change x.app c (𝟙 n ≫ f) (A.map f (A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op a)) = _
  rw [Category.id_comp, (hA c).elim (A.map f _) p]

namespace OnePoint

variable {X : TopCat.{u}} [Unique X]

theorem opens_cases (j : (Opens X)ᵒᵖ) : j = op ⊥ ∨ j = op ⊤ := by
  by_cases h : (default : X) ∈ j.unop
  · right; apply unop_injective; ext x; rw [Subsingleton.elim x default]; simpa using h
  · left; apply unop_injective; ext x; rw [Subsingleton.elim x default]; simpa using h

theorem op_bot_ne_op_top : (op ⊥ : (Opens X)ᵒᵖ) ≠ op ⊤ := fun h => by
  have : (default : X) ∈ ((op ⊤ : (Opens X)ᵒᵖ).unop : Set X) := trivial
  rw [← h] at this; exact this

/-- The restriction `op ⊤ ⟶ op ⊥`. -/
abbrev restr : (op ⊤ : (Opens X)ᵒᵖ) ⟶ op ⊥ := (homOfLE bot_le).op

variable {F G : X.Presheaf SSet.{u}} {T : SSet.{u}}

open Classical in
/-- A map into `Map(F, G)` over a one-point space from its components at `⊤` and `⊥`. -/
noncomputable def endLift
    (p : T ⟶ EnrichedCategory.Hom (V := SSet.{u}) (F.obj (op ⊤)) (G.obj (op ⊤)))
    (q : T ⟶ EnrichedCategory.Hom (V := SSet.{u}) (F.obj (op ⊥)) (G.obj (op ⊥)))
    (h : p ≫ eHomWhiskerLeft SSet.{u} _ (G.map restr) =
      q ≫ eHomWhiskerRight SSet.{u} (F.map restr) _) : T ⟶ enrichedHom SSet.{u} F G :=
  end_.lift (fun j => if hj : j = op ⊤ then p ≫ eqToHom (by rw [hj]; rfl) else
      q ≫ eqToHom (by rw [(opens_cases j).resolve_right hj]; rfl)) fun i j f => by
    change _ ≫ eHomWhiskerLeft SSet.{u} _ (G.map f) = _ ≫ eHomWhiskerRight SSet.{u} (F.map f) _
    rcases opens_cases i with rfl | rfl <;> rcases opens_cases j with rfl | rfl
    · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp [eHomWhiskerLeft_id, eHomWhiskerRight_id]
    · exact absurd (leOfHom f.unop) (by
        intro hle; exact op_bot_ne_op_top (congrArg op (le_antisymm bot_le hle)))
    · obtain rfl : f = restr := Subsingleton.elim _ _
      rw [dif_pos rfl, dif_neg op_bot_ne_op_top]
      exact h
    · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp [eHomWhiskerLeft_id, eHomWhiskerRight_id]

theorem endLift_top {p q h} : endLift (F := F) (G := G) (T := T) p q h ≫
    enrichedHomπ SSet.{u} F G (op ⊤) = p := by
  erw [end_.lift_π]; rw [dif_pos rfl]; rfl

theorem endLift_bot {p q h} : endLift (F := F) (G := G) (T := T) p q h ≫
    enrichedHomπ SSet.{u} F G (op ⊥) = q := by
  erw [end_.lift_π]; rw [dif_neg op_bot_ne_op_top]; rfl

theorem endExt {a b : T ⟶ enrichedHom SSet.{u} F G}
    (h₁ : a ≫ enrichedHomπ SSet.{u} F G (op ⊤) = b ≫ enrichedHomπ SSet.{u} F G (op ⊤))
    (h₂ : a ≫ enrichedHomπ SSet.{u} F G (op ⊥) = b ≫ enrichedHomπ SSet.{u} F G (op ⊥)) :
    a = b :=
  end_.hom_ext fun j => by rcases opens_cases j with rfl | rfl; exacts [h₂, h₁]

/-- If `G(⊥)` has one simplex in each degree, `Map(F, G) ⟶ Map(F(⊤), G(⊤))` is an iso. -/
theorem isIso_π_top (hG : ∀ n, Subsingleton ((G.obj (op ⊥)).obj n)) (g : (G.obj (op ⊥)) _⦋0⦌) :
    IsIso (enrichedHomπ SSet.{u} F G (op ⊤)) := by
  let q : EnrichedCategory.Hom (V := SSet.{u}) (F.obj (op ⊤)) (G.obj (op ⊤)) ⟶
      EnrichedCategory.Hom (V := SSet.{u}) (F.obj (op ⊥)) (G.obj (op ⊥)) :=
    toSubsingleton (subsingleton_eHom hG) fun _ => vtx (toSubsingleton hG fun _ => g)
  let l := endLift (𝟙 _) q (hom_ext_of_subsingleton (subsingleton_eHom hG) _ _)
  exact ⟨l, endExt (by rw [Category.assoc, endLift_top, Category.comp_id, Category.id_comp])
    (hom_ext_of_subsingleton (subsingleton_eHom hG) _ _), endLift_top⟩

/-- The points of an open, as a discrete simplicial set. -/
def pointsSSet (U : Opens X) : SSet.{u} := (Functor.const _).obj U

/-- The inclusion of points along `U ≤ V`. -/
def pointsMap {U V : Opens X} (h : U ⟶ V) : pointsSSet U ⟶ pointsSSet V where
  app _ := ↾fun x => ⟨x.1, leOfHom h x.2⟩

variable (X) in
/-- The skyscraper sheaf `U ↦ Map(U, Z)` at the point. -/
noncomputable def skyscraper (Z : SSet.{u}) : X.Presheaf SSet.{u} where
  obj U := EnrichedCategory.Hom (V := SSet.{u}) (pointsSSet U.unop) Z
  map f := eHomWhiskerRight SSet.{u} (pointsMap f.unop) Z
  map_id U := by
    rw [show pointsMap (𝟙 U).unop = 𝟙 _ from rfl, eHomWhiskerRight_id]
  map_comp f g := by
    rw [← eHomWhiskerRight_comp]; rfl

omit [Unique X] in
theorem isEmpty_pointsSSet_bot : IsEmpty ((pointsSSet (⊥ : Opens X)) _⦋0⦌) :=
  ⟨fun x => x.2⟩

omit [Unique X] in
theorem subsingleton_skyscraper_bot (Z : SSet.{u}) (n) :
    Subsingleton (((skyscraper X Z).obj (op ⊥)).obj n) :=
  subsingleton_eHom_of_isEmpty isEmpty_pointsSSet_bot n

theorem subsingleton_pointsSSet_top (n) : Subsingleton ((pointsSSet (⊤ : Opens X)).obj n) :=
  inferInstanceAs (Subsingleton (⊤ : Opens X))

/-- `Map(U, Z)` at `U = ⊤` is `Z`. -/
noncomputable def skyscraperTopIso (Z : SSet.{u}) : Z ≅ (skyscraper X Z).obj (op ⊤) where
  hom := constEHom _ Z
  inv := evalEHom subsingleton_pointsSSet_top ⟨default, trivial⟩ Z
  hom_inv_id := constEHom_evalEHom _ _ _
  inv_hom_id := constEHom_evalEHom' _ _ _

/-- The vertex of `Map(∅, Z)`. -/
noncomputable def skyBot (Z : SSet.{u}) : ((skyscraper X Z).obj (op ⊥)) _⦋0⦌ :=
  vtx (fromIsEmpty isEmpty_pointsSSet_bot Z)

open HomotopicalAlgebra modelCategoryQuillen in
theorem kanComplex_skyscraper (Z : SSet.{u}) [KanComplex Z] (j : (Opens X)ᵒᵖ) :
    KanComplex ((skyscraper X Z).obj j) := by
  rcases opens_cases j with rfl | rfl
  · exact kanComplex_of_subsingleton (subsingleton_skyscraper_bot Z)
  · exact isFibrant_of_fibration (skyscraperTopIso (X := X) Z).inv

theorem descentMap_self' {Y : TopCat.{u}} (F : Y.Presheaf SSet.{u}) (R : Set (Opens Y))
    (h : R ⊆ R) : TopCat.Presheaf.descentMap F h = 𝟙 _ :=
  enriched_id_comp SSet.{u} _ _

theorem mem_of_nonempty {U : Opens X} {R : Set (Opens X)}
    (hR : R ⊆ Set.Iic U) (hcov : ⋃ V ∈ R, (V : Set X) = U) (hne : R.Nonempty) : U ∈ R := by
  rcases opens_cases (op U) with h | h <;> obtain rfl := op_injective h
  · obtain ⟨V, hV⟩ := hne
    rwa [← le_bot_iff.1 (hR hV)]
  · have : (default : X) ∈ ⋃ V ∈ R, (V : Set X) := by rw [hcov]; trivial
    obtain ⟨V, hV, hx⟩ := Set.mem_iUnion₂.1 this
    rcases opens_cases (op V) with h | h <;> obtain rfl := op_injective h
    · exact hx.elim
    · exact hV

theorem isEmpty_initialSheaf_top : IsEmpty (((initialSheaf X).obj (op ⊤)) _⦋0⦌) :=
  ⟨fun x => op_bot_ne_op_top (X := X) (congrArg op (le_antisymm bot_le
    (((nerveEquiv x).2.2).trans (Set.mem_Iic.1 (nerveEquiv x).2.1))))⟩

/-- A sheaf on a one-point space is determined by its sections: it suffices that it is
objectwise Kan and that `Map(W_{↓⊥}, G)` is weakly contractible. -/
theorem isHomotopySheaf_of_bot {G : X.Presheaf SSet.{u}} (hK : ∀ U, KanComplex (G.obj U))
    (hG : ∀ n, Subsingleton ((G.obj (op ⊥)).obj n)) (g : (G.obj (op ⊥)) _⦋0⦌) :
    TopCat.Presheaf.IsHomotopySheaf G := by
  refine ⟨hK, fun U R hR hlow hcov => ?_⟩
  by_cases hne : R.Nonempty
  · obtain rfl : R = Set.Iic U := le_antisymm hR fun W hW => hlow hW (mem_of_nonempty hR hcov hne)
    rw [descentMap_self']; exact isWeakEquivalence_of_isIso _
  · obtain rfl := Set.not_nonempty_iff_eq_empty.1 hne
    obtain rfl : U = ⊥ := by
      apply SetLike.coe_injective; rw [← hcov]; simp
    have hsub : ∀ n, Subsingleton ((enrichedHom SSet.{u} (initialSheaf X) G).obj n) :=
      subsingleton_enrichedHom _ _ fun V => by
        rcases opens_cases V with rfl | rfl
        · exact subsingleton_eHom hG
        · exact subsingleton_eHom_of_isEmpty isEmpty_initialSheaf_top
    refine isWeakEquivalence_of_subsingleton _ hsub
      (subsingleton_enrichedHom _ _ fun V => subsingleton_eHom_of_isEmpty
        (isEmpty_sieveWeight_empty V)) fun _ => ⟨(endLift
          (toSubsingleton (subsingleton_eHom_of_isEmpty isEmpty_initialSheaf_top)
            fun _ => vtx (fromIsEmpty isEmpty_initialSheaf_top _))
          (toSubsingleton (subsingleton_eHom hG) fun _ => vtx (toSubsingleton hG fun _ => g))
          (hom_ext_of_subsingleton (subsingleton_eHom_of_isEmpty isEmpty_initialSheaf_top) _ _)
            (T := 𝟙_ SSet.{u})).app _ pt⟩

theorem isHomotopySheaf_skyscraper (Z : SSet.{u}) [KanComplex Z] :
    TopCat.Presheaf.IsHomotopySheaf (skyscraper X Z) :=
  isHomotopySheaf_of_bot (kanComplex_skyscraper Z) (subsingleton_skyscraper_bot Z) (skyBot Z)

/-- On a one-point space the unit `K ⟶ Γ(π^* K)` of every constant sheaf is a weak
equivalence (test `π^* ⊣ Γ` against the skyscraper sheaves). -/
theorem isWeakEquivalence_unit {K : SSet.{u}} (c : TopCat.Presheaf.ConstantSheaf X K) :
    IsWeakEquivalence c.unit := by
  refine isWeakEquivalence_of_eHom _ fun Z _ => ⟨_, skyscraperTopIso (X := X) Z, ?_⟩
  have := isIso_π_top (F := c.sheaf) (subsingleton_skyscraper_bot Z) (skyBot Z)
  have h := c.isUniversal _ (isHomotopySheaf_skyscraper Z)
  rw [← IsIso.inv_hom_id_assoc (enrichedHomπ SSet.{u} c.sheaf (skyscraper X Z) (op ⊤))
    (eHomWhiskerRight SSet.{u} c.unit _)]
  exact isWeakEquivalence_comp (isWeakEquivalence_of_isIso _) h

end OnePoint

/-- Characterisation: every map between one-point spaces is a shape equivalence (both global
sections of `π^* K` are `K`). -/
theorem isShapeEquivalence_of_unique {X Y : TopCat.{u}} [Unique X] [Unique Y] (f : X ⟶ Y) :
    TopCat.IsShapeEquivalence f := by
  intro K _ cY cX φ hφ
  have : IsIso (homOfLE (le_top : (Opens.map f).obj ⊤ ≤ ⊤)) :=
    ⟨homOfLE (by simp), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine isWeakEquivalence_of_comp_left (OnePoint.isWeakEquivalence_unit cY) ?_
  rw [hφ]
  exact isWeakEquivalence_comp (OnePoint.isWeakEquivalence_unit cX) (isWeakEquivalence_of_isIso _)

/-- `|Sing pt|` is a one-point space. -/
noncomputable instance : Unique ((TopCat.toSSet ⋙ SSet.toTop).obj (TopCat.of PUnit.{u + 1})) := by
  have hS : ∀ n, Subsingleton ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).obj n) := fun n =>
    ⟨fun a b => (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ => rfl)⟩
  let v : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋0⦌ :=
    (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ PUnit.unit)
  let e : TopCat.toSSet.obj (TopCat.of PUnit.{u + 1}) ≅ Δ[0] :=
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := yonedaEquiv.symm v
      hom_inv_id := hom_ext_of_subsingleton hS _ _
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  exact (TopCat.homeoOfIso (SSet.toTop.mapIso e)).toEquiv.unique

/-- Example (the second genuine case): the one-point space has singular shape. -/
theorem hasSingularShape_punit : TopCat.HasSingularShape (TopCat.of PUnit.{u + 1}) :=
  have : Unique ((𝟭 TopCat.{u}).obj (TopCat.of PUnit.{u + 1})) :=
    inferInstanceAs (Unique PUnit)
  isShapeEquivalence_of_unique _

/-- If `f ≫ p` and `p` are weak equivalences, so is `f`. -/
theorem isWeakEquivalence_of_comp_right {A B C : SSet.{w}} {f : A ⟶ B} {p : B ⟶ C}
    (hp : IsWeakEquivalence p) (h : IsWeakEquivalence (f ≫ p)) : IsWeakEquivalence f := by
  intro Z _
  refine ⟨fun a => ?_, fun b b' hb => ?_⟩
  · obtain ⟨c, hc⟩ := (h Z).1 a
    exact ⟨p ≫ c, by simpa only [Category.assoc] using hc⟩
  · obtain ⟨c, hc⟩ := (hp Z).1 b
    obtain ⟨c', hc'⟩ := (hp Z).1 b'
    have e := (h Z).2 c c' (by
      simpa only [Category.assoc] using Relation.EqvGen.trans _ _ _ (eqvGen_precomp f hc)
        (Relation.EqvGen.trans _ _ _ hb (Relation.EqvGen.symm _ _ (eqvGen_precomp f hc'))))
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hc)
      (Relation.EqvGen.trans _ _ _ (eqvGen_precomp p e) hc')

/-- The degenerate `n`-simplex of `Map(S, Disc)` at a map `S ⟶ Disc`. -/
def discDegen {S : SSet.{w}} (n : SimplexCategoryᵒᵖ) (k : S ⟶ Disc.{w}) :
    (S.functorHom Disc.{w}).obj n where
  app c _ := k.app c
  naturality θ _ := k.naturality θ

theorem disc_app_edge {S : SSet.{w}} {n : SimplexCategoryᵒᵖ} (x : (S.functorHom Disc.{w}).obj n)
    (ρ : n ⟶ op ⦋1⦌) (v : S _⦋0⦌) :
    x.app _ (ρ ≫ (SimplexCategory.δ 1).op) v = x.app _ (ρ ≫ (SimplexCategory.δ 0).op) v := by
  let v' : S _⦋1⦌ := S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v
  have hv : ∀ i : Fin 2, S.map (SimplexCategory.δ i).op v' = v := fun i => by
    simp only [v']
    rw [← Functor.map_comp_apply, ← op_comp,
      show (SimplexCategory.δ i ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = 𝟙 _ from hom_zero_ext _ _]
    simp
  have h : ∀ i : Fin 2, x.app _ (ρ ≫ (SimplexCategory.δ i).op) v = x.app _ ρ v' := fun i => by
    have := congrArg (fun φ => φ v')
      (congrArg ConcreteCategory.hom (x.naturality (SimplexCategory.δ i).op ρ))
    rw [← hv i]; exact this
  exact (h 1).trans (h 0).symm

theorem disc_app_point {S : SSet.{w}} {n : SimplexCategoryᵒᵖ} (x : (S.functorHom Disc.{w}).obj n)
    (a a' : n ⟶ op ⦋0⦌) (v : S _⦋0⦌) : x.app _ a v = x.app _ a' v := by
  wlog h : a.unop.toOrderHom 0 ≤ a'.unop.toOrderHom 0 generalizing a a'
  · exact (this a' a ((le_total _ _).resolve_left h)).symm
  let ρ : n ⟶ op ⦋1⦌ := (SimplexCategory.mkOfLe (n := n.unop.len) _ _ h).op
  have e1 : ρ ≫ (SimplexCategory.δ 1).op = a := Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => by obtain rfl : i = 0 := Fin.fin_one_eq_zero i; rfl)))
  have e0 : ρ ≫ (SimplexCategory.δ 0).op = a' := Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => by obtain rfl : i = 0 := Fin.fin_one_eq_zero i; rfl)))
  rw [← e1, ← e0]; exact disc_app_edge x ρ v

theorem disc_app_eq {S : SSet.{w}} {n : SimplexCategoryᵒᵖ} (x : (S.functorHom Disc.{w}).obj n)
    {c : SimplexCategoryᵒᵖ} (f f' : n ⟶ c) (s : S.obj c) : x.app c f s = x.app c f' s := by
  let θ : c ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ c.unop 0).op
  have h : ∀ g : n ⟶ c, x.app c g s = x.app _ (g ≫ θ) (S.map θ s) := fun g =>
    (congrArg (fun φ => φ s) (congrArg ConcreteCategory.hom (x.naturality θ g))).symm
  rw [h f, h f']; exact disc_app_point x _ _ _

/-- Every simplex of `Map(S, Disc)` is degenerate at its vertex. -/
theorem eq_discDegen {S : SSet.{w}} {n : SimplexCategoryᵒᵖ} (x : (S.functorHom Disc.{w}).obj n) :
    x = discDegen n (natOfVertex (vertexOf x)) :=
  Functor.functorHom_ext fun c f => by ext s; exact disc_app_eq x _ _ s

/-- Restriction of `Map(-, Disc)` along a weak equivalence is an isomorphism. -/
theorem isIso_eHomWhiskerRight_disc {A B : SSet.{w}} (g : A ⟶ B) (hg : IsWeakEquivalence g) :
    IsIso (eHomWhiskerRight SSet.{w} g Disc.{w}) := by
  have key : ∀ k k' : B ⟶ Disc.{w}, g ≫ k = g ≫ k' → k = k' := fun k k' h =>
    eq_of_eqvGen_disc ((hg Disc).2 k k' (by rw [h]; exact Relation.EqvGen.refl _))
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · rw [eq_discDegen x, eq_discDegen y]
    congr 1
    apply key
    have := congrArg (fun z => natOfVertex (vertexOf z)) hxy
    ext c s
    exact congrArg (fun φ => φ.app c s) this
  · obtain ⟨k, hk⟩ := (hg Disc).1 (natOfVertex (vertexOf y))
    refine ⟨discDegen n k, ?_⟩
    rw [eq_discDegen y, ← eq_of_eqvGen_disc hk]
    exact Functor.functorHom_ext fun _ _ => by ext; rfl

theorem isIso_eHomWhiskerLeft (Z : SSet.{w}) {Y Y' : SSet.{w}} (e : Y ⟶ Y') [IsIso e] :
    IsIso (eHomWhiskerLeft SSet.{w} Z e) :=
  ⟨⟨eHomWhiskerLeft SSet.{w} Z (inv e), by
    rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id], by
    rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id]⟩⟩

namespace OnePoint

open HomotopicalAlgebra

theorem eHomWhiskerRight_eq_pre {A B : SSet.{u}} (i : A ⟶ B) (Y : SSet.{u}) :
    eHomWhiskerRight SSet.{u} i Y = (MonoidalClosed.pre i).app Y := by
  ext n x
  apply Functor.functorHom_ext
  intro m t
  ext a
  change (x.app m t) (i.app m a) = (x.app m (t ≫ 𝟙 m)) (i.app m a)
  rw [Category.comp_id]

theorem rlp_pre_ι {X Y : SSet.{u}} (S : X.Subcomplex)
    (hY : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from Y)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre S.ι).app Y) := by
  let sq₁₃ := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom S.ι
    (terminal.from Y) terminalIsTerminal
  change (MorphismProperty.monomorphisms SSet.{u}).rlp sq₁₃.π
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj.{u} S ∂Δ[n]) sq₁₃,
    Subcomplex.unionProd.pushoutObjObj_ι]
  exact hY _ (show Mono (Subcomplex.ι (S.unionProd ∂Δ[n])) from inferInstance)

theorem isIso_eHomWhiskerRight {X X' : SSet.{u}} (e : X ⟶ X') [IsIso e] (Y : SSet.{u}) :
    IsIso (eHomWhiskerRight SSet.{u} e Y) :=
  ⟨⟨eHomWhiskerRight SSet.{u} (inv e) Y, by
    rw [← eHomWhiskerRight_comp, IsIso.inv_hom_id, eHomWhiskerRight_id], by
    rw [← eHomWhiskerRight_comp, IsIso.hom_inv_id, eHomWhiskerRight_id]⟩⟩

/-- Restriction `Map(B, Y) ⟶ Map(A, Y)` along a mono lifts against all monos when `Y ⟶ *`
does. -/
theorem rlp_eHomWhiskerRight_of_mono {A B Y : SSet.{u}} (m : A ⟶ B) [Mono m]
    (hY : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from Y)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (eHomWhiskerRight SSet.{u} m Y) := by
  have := isIso_eHomWhiskerRight (Subcomplex.toRange m) Y
  rw [← Subcomplex.toRange_ι m, eHomWhiskerRight_comp, eHomWhiskerRight_eq_pre _ Y]
  exact MorphismProperty.comp_mem _ _ _ (rlp_pre_ι _ hY) (MorphismProperty.rlp_of_isIso _ _)

/-- The value at vertex `0` of a simplex of `Δ[1]`. -/
noncomputable def vert₀ {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m) : Fin 2 :=
  (stdSimplex.objEquiv t).toOrderHom 0

theorem vert₀_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (t : (∂Δ[1] : SSet.{u}).obj m) :
    vert₀ ((Δ[1] : SSet.{u}).map θ t.1) = vert₀ t.1 := by
  induction m using Opposite.rec with | op m =>
  induction m' using Opposite.rec with | op m' =>
  obtain ⟨d⟩ := m
  obtain ⟨d'⟩ := m'
  obtain ⟨t, ht⟩ := t
  rw [mem_boundary_iff_notMem_range] at ht
  obtain ⟨j, hj⟩ := ht
  change t (θ.unop.toOrderHom 0) = t 0
  have h1 : t (θ.unop.toOrderHom 0) ≠ j := fun h => hj ⟨_, h⟩
  have h2 : t 0 ≠ j := fun h => hj ⟨_, h⟩
  revert h1 h2
  generalize t (θ.unop.toOrderHom 0) = a
  generalize t 0 = b
  fin_cases a <;> fin_cases b <;> fin_cases j <;> simp

/-- The map `A ⊗ ∂Δ[1] ⟶ A`, `q` at the end `0` and the identity at the end `1`. -/
noncomputable def mix {A : SSet.{u}} (q : A ⟶ A) : A ⊗ (∂Δ[1] : SSet.{u}) ⟶ A where
  app m := ↾fun x => if vert₀ x.2.1 = 0 then q.app m x.1 else x.1
  naturality m m' θ := by
    ext ⟨x, t⟩
    change (if vert₀ ((Δ[1] : SSet.{u}).map θ t.1) = 0 then _ else _) =
      A.map θ (if _ then _ else _)
    rw [vert₀_map]
    split_ifs
    · exact NatTrans.naturality_apply q θ x
    · rfl

/-- The vertex `ε` of `∂Δ[1]`. -/
noncomputable def bdVert (ε : Fin 2) : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm ε, by
    rw [mem_boundary_iff_notMem_range]
    refine ⟨1 - ε, ?_⟩
    rintro ⟨k, hk⟩
    revert hk
    fin_cases ε <;> fin_cases k <;> decide⟩

theorem ι_bdVert (ε : Fin 2) {A : SSet.{u}} :
    lift (𝟙 A) (SSet.const (bdVert ε)) ≫ A ◁ ∂Δ[1].ι =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm ε)) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp; rfl

theorem ι_bdVert_mix (ε : Fin 2) {A : SSet.{u}} (q : A ⟶ A) :
    lift (𝟙 A) (SSet.const (bdVert ε)) ≫ mix q = if ε = 0 then q else 𝟙 A := by
  fin_cases ε <;> ext m x <;> rfl

instance {A : SSet.{u}} : Mono (A ◁ ∂Δ[1].ι) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  rintro ⟨x, t⟩ ⟨x', t'⟩ h
  change (x, t.1) = (x', t'.1) at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext h₁ (Subtype.ext h₂)

/-- A homotopy from a map `Z ⊗ Δ[1] ⟶ Y` and its two ends. -/
noncomputable def homotopyMk {Z Y : SSet.{u}} {f g : Z ⟶ Y} (h : Z ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by ext m ⟨⟨x, hx⟩, _⟩; exact hx.elim

/-- A map lifting against every monomorphism (a trivial fibration) is a weak
equivalence. -/
theorem isWeakEquivalence_of_rlp {A B : SSet.{u}} {p : A ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : IsWeakEquivalence p := by
  have := hp (⊥ : B.Subcomplex).ι (show Mono _ from inferInstance)
  have sq : CommSq (Subcomplex.isInitialBot.to A) (⊥ : B.Subcomplex).ι p (𝟙 B) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hs : sq.lift ≫ p = 𝟙 B := sq.fac_right
  have := hp (A ◁ ∂Δ[1].ι) (show Mono _ from inferInstance)
  have sq₂ : CommSq (mix (p ≫ sq.lift)) (A ◁ ∂Δ[1].ι) p (fst _ _ ≫ p) := ⟨by
    ext m ⟨x, t⟩
    change p.app m (if _ then _ else _) = p.app m x
    split_ifs
    · exact congrArg (fun f => f.app m (p.app m x)) hs
    · rfl⟩
  have H : SSet.Homotopy (p ≫ sq.lift) (𝟙 A) := homotopyMk sq₂.lift
    (by
      change lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫ sq₂.lift = _
      rw [← ι_bdVert 0, Category.assoc, sq₂.fac_left, ι_bdVert_mix]; rfl)
    (by
      change lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) ≫ sq₂.lift = _
      rw [← ι_bdVert 1, Category.assoc, sq₂.fac_left, ι_bdVert_mix]; rfl)
  intro K _
  refine ⟨fun g => ⟨sq.lift ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · refine Relation.EqvGen.rel _ _ ⟨homotopyMk (H.h ≫ g) ?_ ?_⟩
    · rw [← Category.assoc, H.h₀, Category.assoc]
    · rw [← Category.assoc, H.h₁, Category.id_comp]
  · simpa only [← Category.assoc, hs, Category.id_comp] using eqvGen_precomp sq.lift hh

theorem rlp_toUnit_iff {Y : SSet.{u}} :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toUnit Y) ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from Y) := by
  constructor
  · intro h _ _ i hi
    have := h i hi
    exact ⟨fun {t _} _ => have sq : CommSq t i (toUnit Y) (toUnit _) := ⟨toUnit_unique _ _⟩
      ⟨⟨{ l := sq.lift, fac_left := sq.fac_left, fac_right := terminal.hom_ext _ _ }⟩⟩⟩
  · intro h _ _ i hi
    have := h i hi
    exact ⟨fun {t _} _ =>
      have sq : CommSq t i (terminal.from Y) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
      ⟨⟨{ l := sq.lift, fac_left := sq.fac_left, fac_right := toUnit_unique _ _ }⟩⟩⟩

/-- `Map(A, Y)` is trivially fibrant if `Y` is. -/
theorem rlp_eHom (A : SSet.{u}) {Y : SSet.{u}}
    (hY : (MorphismProperty.monomorphisms SSet.{u}).rlp (toUnit Y)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (toUnit (EnrichedCategory.Hom (V := SSet.{u}) A Y)) := by
  have hb : IsEmpty (((⊥ : A.Subcomplex) : SSet.{u}).obj (op ⦋0⦌)) := ⟨fun x => x.2.elim⟩
  have : IsIso (toUnit
      (EnrichedCategory.Hom (V := SSet.{u}) ((⊥ : A.Subcomplex) : SSet.{u}) Y)) :=
    ⟨⟨toSubsingleton (subsingleton_eHom_of_isEmpty hb)
      (fun _ => (unitHomEquiv _) (eHomEquiv SSet.{u} (fromIsEmpty hb Y))),
      hom_ext_of_subsingleton (subsingleton_eHom_of_isEmpty hb) _ _, toUnit_unique _ _⟩⟩
  have e : toUnit (EnrichedCategory.Hom (V := SSet.{u}) A Y) =
      eHomWhiskerRight SSet.{u} (⊥ : A.Subcomplex).ι Y ≫ toUnit _ := toUnit_unique _ _
  rw [e, eHomWhiskerRight_eq_pre]
  exact MorphismProperty.comp_mem _ _ _
    (rlp_pre_ι _ (rlp_toUnit_iff.1 hY)) (MorphismProperty.rlp_of_isIso _ _)

/-- `n ↦ ∏_m ((m ⟶ n) → Option S_m)`, the right adjoint of the underlying graded set
applied to `Option ∘ S`. -/
def gradedCod (S : SSet.{u}) : SSet.{u} where
  obj n := ∀ m : SimplexCategory, (m ⟶ n.unop) → Option (S.obj (op m))
  map θ := ↾fun w m f => w m (f ≫ θ.unop)

/-- `S ⟶ gradedCod S`, `σ ↦ (f ↦ f^* σ)`. -/
def gradedUnit (S : SSet.{u}) : S ⟶ gradedCod S where
  app n := ↾fun (σ : S.obj n) =>
    (fun (m : SimplexCategory) (f : m ⟶ n.unop) => some (S.map f.op σ) : (gradedCod S).obj n)
  naturality _ _ θ := by
    ext σ; funext m f
    exact congrArg some (Functor.map_comp_apply S θ f.op σ).symm

theorem gradedUnit_injective (S : SSet.{u}) {n : SimplexCategoryᵒᵖ} {σ τ : S.obj n}
    (h : (gradedUnit S).app n σ = (gradedUnit S).app n τ) : σ = τ := by
  have h' : some (S.map (𝟙 n) σ) = some (S.map (𝟙 n) τ) :=
    congrArg (fun w : (gradedCod S).obj n => w n.unop (𝟙 _)) h
  simpa using h'

theorem rlp_gradedCod (S : SSet.{u}) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toUnit (gradedCod S)) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t _} _ => ?_⟩
  classical
  let σ : (gradedCod S) _⦋n⦌ := fun m f =>
    if h : stdSimplex.objEquiv.symm f ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op m) then
      (show (gradedCod S).obj (op m) from t.app (op m) ⟨_, h⟩) m (𝟙 m) else none
  refine ⟨⟨{ l := yonedaEquiv.symm σ, fac_left := ?_, fac_right := toUnit_unique _ _ }⟩⟩
  ext m ⟨x, hx⟩
  funext k g
  have hx' : stdSimplex.objEquiv.symm (g ≫ stdSimplex.objEquiv x) =
      (Δ[n] : SSet.{u}).map g.op x := by
    have := stdSimplex.map_objEquiv_symm (n := ⦋n⦌) (stdSimplex.objEquiv x) g.op
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  have hmem : stdSimplex.objEquiv.symm (g ≫ stdSimplex.objEquiv x) ∈
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op k) := by
    rw [hx']; exact (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).map g.op hx
  change σ k (g ≫ stdSimplex.objEquiv x) = _
  simp only [σ, dif_pos hmem]
  have e := congrFun (congrFun (NatTrans.naturality_apply t g.op ⟨x, hx⟩) k) (𝟙 k)
  refine Eq.trans (congrArg (fun y => (show (gradedCod S).obj (op k) from t.app (op k) y) k (𝟙 k))
    (Subtype.ext hx' : (⟨_, hmem⟩ : (∂Δ[n] : SSet.{u}).obj (op k)) =
      (∂Δ[n] : SSet.{u}).map g.op ⟨x, hx⟩)) (e.trans ?_)
  change (show (gradedCod S).obj m from t.app m ⟨x, hx⟩) k (𝟙 k ≫ g) = _
  rw [Category.id_comp]; rfl

variable {X : TopCat.{u}} [Unique X]

/-- `U ↦ {(a, w) ∈ A(U) × G(A(⊤)) | ⊤ ≤ U → w = η(a|⊤)}`. -/
def monoSub (A : X.Presheaf SSet.{u}) (U : (Opens X)ᵒᵖ) :
    (A.obj U ⊗ gradedCod (A.obj (op ⊤))).Subcomplex where
  obj m := {p | ∀ h : ⊤ ≤ U.unop,
    p.2 = (gradedUnit _).app m ((A.map (homOfLE h).op).app m p.1)}
  map {m m'} θ p hp h := by
    change (gradedCod _).map θ p.2 =
      (gradedUnit _).app m' ((A.map _).app m' ((A.obj U).map θ p.1))
    rw [hp h, NatTrans.naturality_apply, NatTrans.naturality_apply]

/-- Restriction of `monoSub`. -/
noncomputable def monoMap (A : X.Presheaf SSet.{u}) {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) :
    (monoSub A U : SSet.{u}) ⟶ (monoSub A V : SSet.{u}) :=
  Subcomplex.lift ((monoSub A U).ι ≫ A.map f ▷ _) (by
    rintro m _ ⟨p, rfl⟩ h
    refine (p.2 (h.trans (leOfHom f.unop))).trans ?_
    change _ = (gradedUnit _).app m ((A.map f ≫ A.map (homOfLE h).op).app m p.1.1)
    rw [← A.map_comp]; rfl)

/-- The presheaf `monoSub A`. -/
noncomputable def monoPresheaf (A : X.Presheaf SSet.{u}) : X.Presheaf SSet.{u} where
  obj U := (monoSub A U : SSet.{u})
  map f := monoMap A f
  map_id U := by
    ext m p; refine Subtype.ext (Prod.ext ?_ rfl)
    change (A.map (𝟙 U)).app m p.1.1 = p.1.1
    rw [A.map_id]; rfl
  map_comp f g := by
    ext m p; refine Subtype.ext (Prod.ext ?_ rfl)
    change (A.map (f ≫ g)).app m p.1.1 = (A.map g).app m ((A.map f).app m p.1.1)
    rw [A.map_comp]; rfl

/-- The projection `monoPresheaf A ⟶ A`. -/
noncomputable def monoπ (A : X.Presheaf SSet.{u}) : monoPresheaf A ⟶ A where
  app U := (monoSub A U).ι ≫ fst _ _

theorem rlp_monoπ (A : X.Presheaf SSet.{u}) (U : (Opens X)ᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((monoπ A).app U) := by
  intro K L i hi
  refine ⟨fun {t s} sq => ?_⟩
  by_cases hU : ⊤ ≤ U.unop
  · let l : L ⟶ (monoPresheaf A).obj U := Subcomplex.lift
      (lift s (s ≫ A.map (homOfLE hU).op ≫ gradedUnit _)) (by
        rintro m _ ⟨x, rfl⟩ h
        rfl)
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := rfl }⟩⟩
    apply (cancel_mono (monoSub A U).ι).1
    apply CartesianMonoidalCategory.hom_ext
    · ext m x
      exact congrArg (fun φ => φ.app m x) sq.w.symm
    · ext m x
      have h1 := (t.app m x).2 hU
      have h2 := congrArg (fun φ => φ.app m x) sq.w
      change (gradedUnit _).app m ((A.map (homOfLE hU).op).app m (s.app m (i.app m x))) =
        (t.app m x).1.2
      rw [h1]
      exact congrArg (fun y => (gradedUnit _).app m ((A.map (homOfLE hU).op).app m y)) h2.symm
  · have : HasLiftingProperty i (toUnit (gradedCod (A.obj (op ⊤)))) :=
      rlp_gradedCod _ i hi
    have sq₂ : CommSq (t ≫ (monoSub A U).ι ≫ snd _ _) i (toUnit _) (toUnit L) :=
      ⟨toUnit_unique _ _⟩
    let l : L ⟶ (monoPresheaf A).obj U := Subcomplex.lift (lift s sq₂.lift) (by
      rintro m _ ⟨x, rfl⟩ h
      exact absurd h hU)
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := rfl }⟩⟩
    apply (cancel_mono (monoSub A U).ι).1
    apply CartesianMonoidalCategory.hom_ext
    · ext m x
      exact congrArg (fun φ => φ.app m x) sq.w.symm
    · ext m x
      exact congrArg (fun φ => φ.app m x) sq₂.fac_left

/-- A projectively cofibrant presheaf on a one-point space has mono restriction
`A(⊤) ⟶ A(∅)`. -/
theorem mono_map_restr {A : X.Presheaf SSet.{u}}
    (hA : TopCat.Presheaf.IsProjectivelyCofibrant A) : Mono (A.map restr) := by
  obtain ⟨b, hb⟩ := hA (monoπ A) (rlp_monoπ A) (𝟙 A)
  have hb' : ∀ m (x : (A.obj (op ⊤)).obj m), ((b.app (op ⊤)).app m x).1.1 = x := fun m x =>
    congrArg (fun φ => (φ.app (op ⊤)).app m x) hb
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro x y hxy
  have h2 : ∀ z, ((b.app (op ⊤)).app m z).1.2 =
      ((b.app (op ⊥)).app m ((A.map restr).app m z)).1.2 := fun z =>
    (congrArg (fun φ => (φ.app m z).1.2) (b.naturality restr)).symm
  have hz : ∀ z, ((b.app (op ⊤)).app m z).1.2 = (gradedUnit _).app m z := fun z => by
    refine (((b.app (op ⊤)).app m z).2 le_rfl).trans ?_
    rw [hb']
    change (gradedUnit _).app m ((A.map (𝟙 _)).app m z) = _
    rw [A.map_id]; rfl
  apply gradedUnit_injective
  rw [← hz, ← hz, h2, h2]
  rw [hxy]

/-- For `A` with mono restriction and `F(∅)` trivially fibrant, evaluation
`Map(A, F) ⟶ Map(A(⊤), F(⊤))` is a trivial fibration. -/
theorem rlp_π_top {A F : X.Presheaf SSet.{u}} [Mono (A.map restr)]
    (hF : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from (F.obj (op ⊥)))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (enrichedHomπ SSet.{u} A F (op ⊤)) := by
  intro P Q i hi
  have := rlp_eHomWhiskerRight_of_mono (A.map restr) hF i hi
  refine ⟨fun {a b} sq => ?_⟩
  have sq₂ : CommSq (a ≫ enrichedHomπ SSet.{u} A F (op ⊥)) i
      (eHomWhiskerRight SSet.{u} (A.map restr) (F.obj (op ⊥)))
      (b ≫ eHomWhiskerLeft SSet.{u} _ (F.map restr)) := ⟨by
    rw [Category.assoc, ← enrichedHom_condition, ← Category.assoc, sq.w, Category.assoc]⟩
  exact ⟨⟨CommSq.LiftStruct.mk (endLift b sq₂.lift sq₂.fac_right.symm)
    (endExt (by rw [Category.assoc, endLift_top, sq.w])
      (by rw [Category.assoc, endLift_bot, sq₂.fac_left])) endLift_top⟩⟩

/-- On a one-point space, a stalkwise weak equivalence is one on global sections. -/
theorem isWeakEquivalence_app_top {A B : X.Presheaf SSet.{u}} (g : A ⟶ B)
    (hg : ∀ x : X, IsWeakEquivalence ((TopCat.Presheaf.stalkFunctor SSet.{u} x).map g)) :
    IsWeakEquivalence (g.app (op ⊤)) := by
  have hle : ∀ U : (OpenNhds (default : X))ᵒᵖ, ⊤ ≤ U.unop.1 := fun U y _ => by
    rw [Subsingleton.elim y default]; exact U.unop.2
  have hiso : ∀ F : X.Presheaf SSet.{u}, IsIso (F.germ ⊤ (default : X) trivial) := fun F =>
    ⟨colimit.desc ((OpenNhds.inclusion (default : X)).op ⋙ F) ⟨F.obj (op ⊤),
      { app U := F.map (homOfLE (hle U)).op
        naturality U V f := by
          dsimp; rw [Category.comp_id]; exact (F.map_comp _ _).symm }⟩,
      by erw [colimit.ι_desc]; exact F.map_id _,
      TopCat.Presheaf.stalk_hom_ext F fun U hU => by
        rw [Category.comp_id]
        refine (Category.assoc _ _ _).symm.trans ?_
        erw [colimit.ι_desc]
        exact TopCat.Presheaf.germ_res F (homOfLE (hle (op ⟨U, hU⟩))) _ _⟩
  have e := TopCat.Presheaf.stalkFunctor_map_germ (C := SSet.{u}) ⊤ (default : X) trivial g
  refine isWeakEquivalence_of_comp_right (@isWeakEquivalence_of_isIso _ _ _ (hiso B)) ?_
  rw [← e]
  exact isWeakEquivalence_comp (@isWeakEquivalence_of_isIso _ _ _ (hiso A)) (hg _)

theorem precomp_π {A B F : X.Presheaf SSet.{u}} (g : A ⟶ B) (j : (Opens X)ᵒᵖ) :
    ((λ_ _).inv ≫ homEquiv SSet.{u} g ▷ _ ≫ enrichedComp SSet.{u} A B F) ≫
      enrichedHomπ SSet.{u} A F j =
      enrichedHomπ SSet.{u} B F j ≫ eHomWhiskerRight SSet.{u} (g.app j) (F.obj j) := by
  have h1 : enrichedComp SSet.{u} A B F ≫ enrichedHomπ SSet.{u} A F j =
      (enrichedHomπ SSet.{u} A B j ⊗ₘ enrichedHomπ SSet.{u} B F j) ≫
        eComp SSet.{u} (A.obj j) (B.obj j) (F.obj j) :=
    enrichedComp_π (V := SSet.{u}) (F₁ := A) (F₂ := B) (F₃ := F) j
  have h2 : homEquiv SSet.{u} g ≫ enrichedHomπ SSet.{u} A B j = eHomEquiv SSet.{u} (g.app j) :=
    homEquiv_apply_π (V := SSet.{u}) g j
  rw [Category.assoc, Category.assoc, h1, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, h2,
    Category.id_comp, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
  rfl

end OnePoint

open OnePoint

/-- The one-point space. -/
abbrev punitSpace : TopCat.{0} := TopCat.of PUnit.{1}

instance : Unique punitSpace := inferInstanceAs (Unique PUnit)

/-- The codiscrete simplicial set on `ULift Prop`: an `n`-simplex is any
`n + 1`-tuple. -/
def codisc : SSet.{0} where
  obj m := Fin (m.unop.len + 1) → ULift.{0} Prop
  map θ := ↾fun σ => σ ∘ θ.unop.toOrderHom

theorem rlp_codisc : (MorphismProperty.monomorphisms SSet.{0}).rlp (toUnit codisc) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t _} _ => ?_⟩
  let σ : codisc _⦋n⦌ := fun k => if h : ∃ j, j ≠ k then
    t.app _ ⟨SSet.stdSimplex.const n k (Opposite.op ⦋0⦌), by
      rw [mem_boundary_iff_notMem_range]
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by rintro ⟨i, hi⟩; exact hj hi.symm⟩⟩ 0 else ULift.up False
  refine ⟨⟨{ l := yonedaEquiv.symm σ, fac_left := ?_, fac_right := toUnit_unique _ _ }⟩⟩
  ext m ⟨x, hx⟩
  induction m using Opposite.rec with | op m =>
  obtain ⟨d⟩ := m
  funext i
  change σ (x i) = _
  have hx' := hx
  rw [mem_boundary_iff_notMem_range] at hx'
  obtain ⟨j, hj⟩ := hx'
  have h : ∃ j, j ≠ x i := ⟨j, fun h => hj ⟨i, h.symm⟩⟩
  simp only [σ, dif_pos h]
  have e := congrArg (fun f => f 0)
    (NatTrans.naturality_apply t (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op ⟨x, hx⟩)
  refine Eq.trans ?_ e
  congr 2

/-- The sections of `π^* Disc` over `j`: all tuples over `∅`, constant ones over the
point. -/
def discSectionsSub (j : (Opens punitSpace)ᵒᵖ) : codisc.Subcomplex where
  obj m := {σ | (j.unop : Set punitSpace).Nonempty → ∀ k, σ k = σ 0}
  map _ _ hσ hne _ := (hσ hne _).trans (hσ hne _).symm

theorem discSectionsSub_mono {i j : (Opens punitSpace)ᵒᵖ} (f : i ⟶ j) :
    discSectionsSub i ≤ discSectionsSub j := fun _ _ hσ hne =>
  hσ (hne.mono (leOfHom f.unop))

/-- The constant sheaf `π^* Disc` on the point at the two-point Kan complex `Disc` (`∂Δ[1]` up to
isomorphism): `Disc` over the point, the contractible codiscrete simplicial set over `∅`. -/
noncomputable def discSheaf : punitSpace.Presheaf SSet.{0} where
  obj j := (discSectionsSub j : SSet.{0})
  map f := Subcomplex.homOfLE (discSectionsSub_mono f)

/-- `Γ(π^* Disc) ≅ Disc`. -/
def discSections : discSheaf.obj (op ⊤) ⟶ Disc.{0} where
  app _ := ↾fun σ => σ.1 0
  naturality _ _ θ := by
    ext σ; exact σ.2 ⟨PUnit.unit, trivial⟩ _

instance : IsIso discSections :=
  ⟨{ app _ := ↾fun b => ⟨fun _ => b, fun _ _ => rfl⟩ },
    by ext m σ; apply Subtype.ext; funext k; exact (σ.2 ⟨PUnit.unit, trivial⟩ k).symm, rfl⟩

instance : IsIso (discSectionsSub (op ⊥)).ι :=
  ⟨⟨{ app _ := ↾fun σ => ⟨σ, fun ⟨_, hx⟩ => hx.elim⟩ }, rfl, rfl⟩⟩

theorem rlp_discSheaf_bot :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (toUnit (discSheaf.obj (op ⊥))) := by
  have e : toUnit (discSheaf.obj (op ⊥)) = (discSectionsSub (op ⊥)).ι ≫ toUnit codisc :=
    toUnit_unique _ _
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _) rlp_codisc

open HomotopicalAlgebra modelCategoryQuillen in
theorem kanComplex_discSheaf (j : (Opens punitSpace)ᵒᵖ) : KanComplex (discSheaf.obj j) := by
  rcases opens_cases j with rfl | rfl
  · refine (isFibrant_iff _).2 ⟨?_⟩
    rw [fibrations_eq]
    intro _ _ _ hf
    simp only [J, MorphismProperty.iSup_iff] at hf
    obtain ⟨n, ⟨i⟩⟩ := hf
    exact (rlp_toUnit_iff.1 rlp_discSheaf_bot) _ (show Mono _ from inferInstance)
  · exact isFibrant_of_fibration discSections

/-- `Map(W_{↓⊥}(∅), F(∅)) ⟶ Map(W_{↓⊥}, F)` on the point. -/
noncomputable def initialWeightLift (F : punitSpace.Presheaf SSet.{0}) :
    EnrichedCategory.Hom (V := SSet.{0}) ((initialSheaf punitSpace).obj (op ⊥)) (F.obj (op ⊥)) ⟶
      enrichedHom SSet.{0} (initialSheaf punitSpace) F :=
  endLift (toSubsingleton (subsingleton_eHom_of_isEmpty isEmpty_initialSheaf_top)
      fun _ => vtx (fromIsEmpty isEmpty_initialSheaf_top _)) (𝟙 _)
    (hom_ext_of_subsingleton (subsingleton_eHom_of_isEmpty isEmpty_initialSheaf_top) _ _)

theorem π_initialWeightLift (F : punitSpace.Presheaf SSet.{0}) :
    enrichedHomπ SSet.{0} (initialSheaf punitSpace) F (op ⊥) ≫ initialWeightLift F = 𝟙 _ :=
  endExt (hom_ext_of_subsingleton (subsingleton_eHom_of_isEmpty isEmpty_initialSheaf_top) _ _)
    (by rw [Category.assoc, initialWeightLift, endLift_bot, Category.comp_id, Category.id_comp])

theorem isHomotopySheaf_discSheaf : TopCat.Presheaf.IsHomotopySheaf discSheaf := by
  refine ⟨kanComplex_discSheaf, fun U R hR hlow hcov => ?_⟩
  by_cases hne : R.Nonempty
  · obtain rfl : R = Set.Iic U := le_antisymm hR fun W hW => hlow hW (mem_of_nonempty hR hcov hne)
    rw [descentMap_self']; exact isWeakEquivalence_of_isIso _
  · obtain rfl := Set.not_nonempty_iff_eq_empty.1 hne
    obtain rfl : U = ⊥ := by
      apply SetLike.coe_injective; rw [← hcov]; simp
    refine isWeakEquivalence_of_toUnit _ ?_ (isWeakEquivalence_of_subsingleton _
      (subsingleton_enrichedHom _ _ fun V => subsingleton_eHom_of_isEmpty
        (isEmpty_sieveWeight_empty V)) subsingleton_unit
      fun _ => ⟨vertexOfHom (fromEmptyWeight discSheaf)⟩)
    exact isWeakEquivalence_toUnit_of_retract _ _ (π_initialWeightLift _)
      (isWeakEquivalence_of_rlp (rlp_eHom _ rlp_discSheaf_bot))

/-- Example: `Γ(π^* Disc) = Disc` has two vertices, so `π^* Disc` is not objectwise
subsingleton. -/
theorem not_subsingleton_discSheaf_top :
    ¬ Subsingleton ((discSheaf.obj (op ⊤)) _⦋0⦌) := fun h =>
  absurd (congrArg (fun σ => (σ.1 0).down) (h.elim ⟨fun _ => ULift.up True, fun _ _ => rfl⟩
    ⟨fun _ => ULift.up False, fun _ _ => rfl⟩)) (by simp)

/-- Characterisation (kills M11): the constant sheaf `π^* Disc` on the point, whose global
sections `Disc` have two vertices, is hypercomplete. Cofibrancy of `A` and `B` makes
`Map(A, π^* Disc) ⟶ Map(A(⊤), Disc)` a trivial fibration; a stalkwise weak equivalence `A ⟶ B` is
one on `⊤`, and restriction of `Map(-, Disc)` along it is an isomorphism. Without the cofibrancy
binders the statement fails: `B = (Disc, Δ⁰) ⟶ A = π^* Disc` is a stalkwise weak equivalence
and `Map(π^* Disc, π^* Disc)` has four components, `Map(B, π^* Disc)` two. -/
theorem isHypercomplete_discSheaf : TopCat.Presheaf.IsHypercomplete discSheaf := by
  refine ⟨isHomotopySheaf_discSheaf, fun A B g _ _ hA hB hg => ?_⟩
  have := mono_map_restr hA
  have := mono_map_restr hB
  have hF := rlp_toUnit_iff.1 rlp_discSheaf_bot
  have hπA := isWeakEquivalence_of_rlp (rlp_π_top (A := A) (F := discSheaf) hF)
  have hπB := isWeakEquivalence_of_rlp (rlp_π_top (A := B) (F := discSheaf) hF)
  have hg' := isWeakEquivalence_app_top g hg
  have := isIso_eHomWhiskerRight_disc (g.app (op ⊤)) hg'
  have := isIso_eHomWhiskerLeft (A.obj (op ⊤)) discSections
  have : IsIso (eHomWhiskerRight SSet.{0} (g.app (op ⊤)) (discSheaf.obj (op ⊤)) ≫
      eHomWhiskerLeft SSet.{0} (A.obj (op ⊤)) discSections) := by
    rw [← eHom_whisker_exchange]
    have := isIso_eHomWhiskerLeft (B.obj (op ⊤)) discSections
    infer_instance
  have := IsIso.of_isIso_comp_right
    (eHomWhiskerRight SSet.{0} (g.app (op ⊤)) (discSheaf.obj (op ⊤)))
    (eHomWhiskerLeft SSet.{0} (A.obj (op ⊤)) discSections)
  refine isWeakEquivalence_of_comp_right hπA ?_
  rw [precomp_π]
  exact isWeakEquivalence_comp hπB (isWeakEquivalence_of_isIso _)

namespace Sierpinski

open HomotopicalAlgebra

theorem horn_ι_eq_const (ε : Fin 2) :
    Λ[1, ε].ι = SSet.const (stdSimplex.obj₀Equiv.{u}.symm ε) := by
  ext m ⟨t, ht⟩
  induction m using Opposite.rec with | op m =>
  obtain ⟨d⟩ := m
  rw [mem_horn_iff_notMem_range] at ht
  obtain ⟨j, hj, hjr⟩ := ht
  refine SSet.stdSimplex.ext _ _ fun k => ?_
  change t k = _
  have : t k ≠ j := fun h => hjr ⟨k, h⟩
  revert this hj
  generalize t k = a
  change ∀ _, _ → a = ε
  fin_cases ε <;> fin_cases j <;> fin_cases a <;> simp

/-- Homotopy extension for a Kan target along a subcomplex inclusion. -/
theorem hep {Z Y B : SSet.{u}} [KanComplex Y] (S : B.Subcomplex) (ε : Fin 2)
    (H : Z ⊗ Δ[1] ⟶ Y) (k : Z ⟶ Y)
    (hk : lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm ε)) ≫ H = k)
    (a : (S : SSet.{u}) ⟶ Z) (b : B ⟶ Y) (hb : S.ι ≫ b = a ≫ k) :
    ∃ l : B ⊗ Δ[1] ⟶ Y, S.ι ▷ Δ[1] ≫ l = a ▷ Δ[1] ≫ H := by
  let sq := Subcomplex.unionProd.pushoutObjObj S Λ[1, ε]
  have hc : S.ι ▷ _ ≫ (fst _ _ ≫ b) = S.toSSet ◁ Λ[1, ε].ι ≫ (a ▷ Δ[1] ≫ H) := by
    have e : S.toSSet ◁ Λ[1, ε].ι ≫ a ▷ Δ[1] =
        fst _ _ ≫ a ≫ lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm ε)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [horn_ι_eq_const]
    rw [reassoc_of% e, hk, whiskerRight_fst_assoc, ← hb]
  have hA : anodyneExtensions sq.ι :=
    anodyneExtensions_pushoutObjObjι sq (anodyneExtensions.horn_ι ε)
  have := hA (terminal.from Y) (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  have sq' : CommSq (sq.isPushout.desc _ _ hc) sq.ι (terminal.from Y) (terminal.from _) :=
    ⟨by subsingleton⟩
  refine ⟨sq'.lift, ?_⟩
  rw [show S.ι ▷ Δ[1] = sq.inr ≫ sq.ι from sq.inr_ι.symm, Category.assoc,
    sq'.fac_left]
  exact sq.isPushout.inr_desc _ _ hc

/-- `f : Z ⟶ Y` carries every map from a subcomplex `S` of `B` to a map extending to
`B`. -/
def Extends {Z Y B : SSet.{u}} (S : B.Subcomplex) (f : Z ⟶ Y) : Prop :=
  ∀ a : (S : SSet.{u}) ⟶ Z, ∃ b : B ⟶ Y, S.ι ≫ b = a ≫ f

theorem extends_iff_of_homotopy {Z Y B : SSet.{u}} [KanComplex Y] (S : B.Subcomplex)
    {f g : Z ⟶ Y} (H : SSet.Homotopy f g) : Extends S f ↔ Extends S g := by
  constructor
  · intro hf a
    obtain ⟨b, hb⟩ := hf a
    obtain ⟨l, hl⟩ := hep S 0 H.h f H.h₀ a b hb
    refine ⟨ι₁ ≫ l, ?_⟩
    rw [← ι₁_comp_assoc, hl, ι₁_comp_assoc, H.h₁]
  · intro hg a
    obtain ⟨b, hb⟩ := hg a
    obtain ⟨l, hl⟩ := hep S 1 H.h g H.h₁ a b hb
    refine ⟨ι₀ ≫ l, ?_⟩
    rw [← ι₀_comp_assoc, hl, ι₀_comp_assoc, H.h₀]

theorem extends_iff_of_eqvGen {Z Y B : SSet.{u}} [KanComplex Y] (S : B.Subcomplex)
    {f g : Z ⟶ Y} (h : Relation.EqvGen (fun a b : Z ⟶ Y ↦ Nonempty (SSet.Homotopy a b)) f g) :
    Extends S f ↔ Extends S g := by
  induction h with
  | rel a b r => exact extends_iff_of_homotopy S r.some
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A weakly contractible Kan complex is trivially fibrant. -/
theorem rlp_terminal_from {W : SSet.{u}} [KanComplex W]
    (hY : IsWeakEquivalence (toUnit W)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from W) := by
  obtain ⟨c, hc⟩ := (hY W).1 (𝟙 W)
  rw [rlp_monomorphisms]
  rintro P Q _ ⟨n⟩
  have h₀ : Extends ∂Δ[n] (toUnit W ≫ c) := fun a =>
    ⟨toUnit _ ≫ c, by rw [← Category.assoc, ← Category.assoc]; congr 1⟩
  have h₁ := (extends_iff_of_eqvGen ∂Δ[n] hc).1 h₀
  refine ⟨fun {t _} _ => ?_⟩
  obtain ⟨b, hb⟩ := h₁ t
  exact ⟨⟨CommSq.LiftStruct.mk b (by rw [hb, Category.comp_id]) (by subsingleton)⟩⟩

/-- The Sierpiński space `Prop` (`{True}` open, `{False}` closed). -/
abbrev sierpinski : TopCat.{0} := TopCat.of Prop

/-- The open point `{True}` of the Sierpiński space, neither `∅` nor the whole space. -/
def openPt : Opens sierpinski := ⟨{True}, isOpen_singleton_true⟩

theorem true_mem_openPt : True ∈ openPt := rfl

theorem false_notMem_openPt : False ∉ openPt := fun h => of_eq_true h

theorem openPt_ne_bot : openPt ≠ ⊥ := fun h => by
  have := true_mem_openPt; rw [h] at this; exact this

theorem openPt_ne_top : openPt ≠ ⊤ := fun h => false_notMem_openPt (h ▸ trivial)

theorem opens_cases (W : Opens sierpinski) : W = ⊥ ∨ W = openPt ∨ W = ⊤ := by
  by_cases hF : False ∈ W
  · right; right
    have h : (W : Set Prop) ∈ nhds False := W.isOpen.mem_nhds hF
    rw [nhds_false, Filter.mem_top] at h
    exact SetLike.coe_injective (h.trans Opens.coe_top.symm)
  · have key : ∀ p : Prop, p ∈ W ↔ p ∧ True ∈ W := fun p => by
      rcases Classical.propComplete p with rfl | rfl
      · simp
      · simpa using hF
    by_cases hT : True ∈ W
    · right; left
      refine SetLike.ext fun p => (key p).trans ?_
      simp only [hT, and_true]
      exact ⟨fun hp => eq_true hp, fun hp => of_eq_true hp⟩
    · left
      refine SetLike.ext fun p => (key p).trans ?_
      simp [hT]

theorem op_cases (j : (Opens sierpinski)ᵒᵖ) : j = op ⊥ ∨ j = op openPt ∨ j = op ⊤ := by
  induction j using Opposite.rec with | op W =>
  rcases opens_cases W with rfl | rfl | rfl <;> simp

theorem op_top_ne_openPt : (op ⊤ : (Opens sierpinski)ᵒᵖ) ≠ op openPt := fun h =>
  openPt_ne_top (op_injective h).symm

theorem top_ne_bot : (⊤ : Opens sierpinski) ≠ ⊥ := fun h =>
  openPt_ne_bot (le_bot_iff.1 (le_top.trans h.le))

theorem op_top_ne_bot : (op ⊤ : (Opens sierpinski)ᵒᵖ) ≠ op ⊥ := fun h =>
  top_ne_bot (op_injective h)

theorem op_openPt_ne_bot : (op openPt : (Opens sierpinski)ᵒᵖ) ≠ op ⊥ := fun h =>
  openPt_ne_bot (op_injective h)

/-- The restriction `op ⊤ ⟶ op {True}`. -/
abbrev rTU : (op ⊤ : (Opens sierpinski)ᵒᵖ) ⟶ op openPt := (homOfLE le_top).op

/-- The restriction `op {True} ⟶ op ⊥`. -/
abbrev rUB : (op openPt : (Opens sierpinski)ᵒᵖ) ⟶ op ⊥ := (homOfLE bot_le).op

variable {F G : sierpinski.Presheaf SSet.{0}} {T : SSet.{0}}

open Classical in
/-- A map into `Map(F, G)` over the Sierpiński space from its components at `⊤`, `{True}`
and `⊥`, compatible along the two generating restrictions. -/
noncomputable def endLift
    (p : T ⟶ EnrichedCategory.Hom (V := SSet.{0}) (F.obj (op ⊤)) (G.obj (op ⊤)))
    (q : T ⟶ EnrichedCategory.Hom (V := SSet.{0}) (F.obj (op openPt)) (G.obj (op openPt)))
    (r : T ⟶ EnrichedCategory.Hom (V := SSet.{0}) (F.obj (op ⊥)) (G.obj (op ⊥)))
    (hpq : p ≫ eHomWhiskerLeft SSet.{0} _ (G.map rTU) =
      q ≫ eHomWhiskerRight SSet.{0} (F.map rTU) _)
    (hqr : q ≫ eHomWhiskerLeft SSet.{0} _ (G.map rUB) =
      r ≫ eHomWhiskerRight SSet.{0} (F.map rUB) _) : T ⟶ enrichedHom SSet.{0} F G :=
  end_.lift (fun j => if h₁ : j = op ⊤ then p ≫ eqToHom (by rw [h₁]; rfl) else
      if h₂ : j = op openPt then q ≫ eqToHom (by rw [h₂]; rfl) else
        r ≫ eqToHom (by rw [(op_cases j).resolve_right (not_or.2 ⟨h₂, h₁⟩)]; rfl))
    fun i j f => by
    change _ ≫ eHomWhiskerLeft SSet.{0} _ (G.map f) = _ ≫ eHomWhiskerRight SSet.{0} (F.map f) _
    rcases op_cases i with rfl | rfl | rfl <;> rcases op_cases j with rfl | rfl | rfl
    · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp [eHomWhiskerLeft_id, eHomWhiskerRight_id]
    · exact absurd (leOfHom f.unop) fun h => openPt_ne_bot (le_bot_iff.1 h)
    · exact absurd (leOfHom f.unop) fun h => top_ne_bot (le_bot_iff.1 h)
    · obtain rfl : f = rUB := Subsingleton.elim _ _
      rw [dif_neg op_top_ne_openPt.symm, dif_pos rfl, dif_neg op_top_ne_bot.symm,
        dif_neg op_openPt_ne_bot.symm]
      exact hqr
    · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp [eHomWhiskerLeft_id, eHomWhiskerRight_id]
    · exact absurd (leOfHom f.unop) fun h => openPt_ne_top (top_le_iff.1 h)
    · obtain rfl : f = rTU ≫ rUB := Subsingleton.elim _ _
      rw [dif_neg op_top_ne_bot.symm, dif_neg op_openPt_ne_bot.symm, dif_pos rfl]
      change (p ≫ 𝟙 _) ≫ _ = (r ≫ 𝟙 _) ≫ _
      rw [Category.comp_id, Category.comp_id, G.map_comp, F.map_comp, eHomWhiskerLeft_comp,
        eHomWhiskerRight_comp, ← Category.assoc, hpq, Category.assoc, ← eHom_whisker_exchange,
        ← Category.assoc, hqr, Category.assoc]
    · obtain rfl : f = rTU := Subsingleton.elim _ _
      rw [dif_pos rfl, dif_neg op_top_ne_openPt.symm, dif_pos rfl]
      exact hpq
    · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp [eHomWhiskerLeft_id, eHomWhiskerRight_id]

variable {p q r hpq hqr}

theorem endLift_top : endLift (F := F) (G := G) (T := T) p q r hpq hqr ≫
    enrichedHomπ SSet.{0} F G (op ⊤) = p := by
  erw [end_.lift_π]; rw [dif_pos rfl]; rfl

theorem endLift_openPt : endLift (F := F) (G := G) (T := T) p q r hpq hqr ≫
    enrichedHomπ SSet.{0} F G (op openPt) = q := by
  erw [end_.lift_π]; rw [dif_neg op_top_ne_openPt.symm, dif_pos rfl]; rfl

theorem endLift_bot : endLift (F := F) (G := G) (T := T) p q r hpq hqr ≫
    enrichedHomπ SSet.{0} F G (op ⊥) = r := by
  erw [end_.lift_π]; rw [dif_neg op_top_ne_bot.symm, dif_neg op_openPt_ne_bot.symm]; rfl

theorem endExt {a b : T ⟶ enrichedHom SSet.{0} F G}
    (h₁ : a ≫ enrichedHomπ SSet.{0} F G (op ⊤) = b ≫ enrichedHomπ SSet.{0} F G (op ⊤))
    (h₂ : a ≫ enrichedHomπ SSet.{0} F G (op openPt) = b ≫ enrichedHomπ SSet.{0} F G (op openPt))
    (h₃ : a ≫ enrichedHomπ SSet.{0} F G (op ⊥) = b ≫ enrichedHomπ SSet.{0} F G (op ⊥)) :
    a = b :=
  end_.hom_ext fun j => by rcases op_cases j with rfl | rfl | rfl; exacts [h₃, h₂, h₁]

theorem isEmpty_initialSheaf_of_ne {W : Opens sierpinski} (hW : W ≠ ⊥) :
    IsEmpty (((initialSheaf sierpinski).obj (op W)) _⦋0⦌) :=
  ⟨fun x => hW (le_bot_iff.1 ((nerveEquiv x).2.2.trans (Set.mem_Iic.1 (nerveEquiv x).2.1)))⟩

/-- `Map(W_{↓⊥}(∅), F(∅)) ⟶ Map(W_{↓⊥}, F)` on the Sierpiński space. -/
noncomputable def initialWeightLift (F : sierpinski.Presheaf SSet.{0}) :
    EnrichedCategory.Hom (V := SSet.{0}) ((initialSheaf sierpinski).obj (op ⊥)) (F.obj (op ⊥)) ⟶
      enrichedHom SSet.{0} (initialSheaf sierpinski) F :=
  endLift
    (toSubsingleton (subsingleton_eHom_of_isEmpty (isEmpty_initialSheaf_of_ne top_ne_bot))
      fun _ => vtx (fromIsEmpty (isEmpty_initialSheaf_of_ne top_ne_bot) _))
    (toSubsingleton (subsingleton_eHom_of_isEmpty (isEmpty_initialSheaf_of_ne openPt_ne_bot))
      fun _ => vtx (fromIsEmpty (isEmpty_initialSheaf_of_ne openPt_ne_bot) _))
    (𝟙 _)
    (hom_ext_of_subsingleton (subsingleton_eHom_of_isEmpty
      (isEmpty_initialSheaf_of_ne top_ne_bot)) _ _)
    (hom_ext_of_subsingleton (subsingleton_eHom_of_isEmpty
      (isEmpty_initialSheaf_of_ne openPt_ne_bot)) _ _)

theorem π_initialWeightLift (F : sierpinski.Presheaf SSet.{0}) :
    enrichedHomπ SSet.{0} (initialSheaf sierpinski) F (op ⊥) ≫ initialWeightLift F = 𝟙 _ :=
  endExt
    (hom_ext_of_subsingleton (subsingleton_eHom_of_isEmpty
      (isEmpty_initialSheaf_of_ne top_ne_bot)) _ _)
    (hom_ext_of_subsingleton (subsingleton_eHom_of_isEmpty
      (isEmpty_initialSheaf_of_ne openPt_ne_bot)) _ _)
    (by rw [Category.assoc, initialWeightLift, endLift_bot, Category.comp_id, Category.id_comp])

/-- The vertex `⊥` of `W_{↓⊥}(∅)`. -/
noncomputable def ptBot : ((initialSheaf sierpinski).obj (op ⊥)) _⦋0⦌ :=
  nerveEquiv.symm ⟨⊥, Set.mem_Iic.2 le_rfl, le_rfl⟩

/-- The sections over `∅` of every sheaf on the Sierpiński space are trivially fibrant
(weakly contractible by descent along the empty sieve, and Kan). -/
theorem rlp_sheaf_bot (G : sierpinski.Presheaf SSet.{0})
    (hG : TopCat.Presheaf.IsHomotopySheaf G) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (terminal.from (G.obj (op ⊥))) := by
  have := hG.1 (op ⊥)
  refine rlp_terminal_from ?_
  have hd := hG.2 ⊥ ∅ (Set.empty_subset _) isLowerSet_empty (by simp)
  have hM : IsWeakEquivalence (toUnit (enrichedHom SSet.{0} (initialSheaf sierpinski) G)) :=
    isWeakEquivalence_of_point hd _ (subsingleton_enrichedHom _ _ fun V =>
      subsingleton_eHom_of_isEmpty (isEmpty_sieveWeight_empty V)) subsingleton_unit
      (vertexOfHom (fromEmptyWeight G)) pt
  refine isWeakEquivalence_toUnit_of_retract (constEHom _ _ ≫ initialWeightLift G)
    (enrichedHomπ SSet.{0} _ G (op ⊥) ≫ evalEHom (subsingleton_initialSheaf (op ⊥)) ptBot _) ?_ hM
  rw [Category.assoc, ← Category.assoc (initialWeightLift G), initialWeightLift, endLift_bot,
    Category.id_comp]
  exact constEHom_evalEHom _ _ _

/-- The sections of `π^* Disc` over `j`: all tuples over `∅`, the constant ones over a
nonempty open. -/
def constSectionsSub (j : (Opens sierpinski)ᵒᵖ) : codisc.Subcomplex where
  obj _ := {σ | (j.unop : Set sierpinski).Nonempty → ∀ k, σ k = σ 0}
  map _ _ hσ hne _ := (hσ hne _).trans (hσ hne _).symm

theorem constSectionsSub_mono {i j : (Opens sierpinski)ᵒᵖ} (f : i ⟶ j) :
    constSectionsSub i ≤ constSectionsSub j := fun _ _ hσ hne =>
  hσ (hne.mono (leOfHom f.unop))

/-- The presheaf `π^* Disc` on the Sierpiński space: `Disc` over `Prop` and over `{True}`,
the contractible codiscrete simplicial set over `∅`. -/
noncomputable def sierpinskiSheaf : sierpinski.Presheaf SSet.{0} where
  obj j := (constSectionsSub j : SSet.{0})
  map f := Subcomplex.homOfLE (constSectionsSub_mono f)

/-- `Disc ⟶ π^* Disc(j)`, the constant tuples. -/
def ofDisc (j : (Opens sierpinski)ᵒᵖ) : Disc.{0} ⟶ sierpinskiSheaf.obj j where
  app _ := ↾fun b => ⟨fun _ => b, fun _ _ => rfl⟩

/-- `π^* Disc(j) ⟶ Disc` over a nonempty open `j`. -/
def toDisc (j : (Opens sierpinski)ᵒᵖ) (hj : (j.unop : Set sierpinski).Nonempty) :
    sierpinskiSheaf.obj j ⟶ Disc.{0} where
  app _ := ↾fun σ => σ.1 0
  naturality _ _ _ := by
    ext σ; exact σ.2 hj _

theorem ofDisc_toDisc (j : (Opens sierpinski)ᵒᵖ) (hj : (j.unop : Set sierpinski).Nonempty) :
    ofDisc j ≫ toDisc j hj = 𝟙 _ := rfl

theorem toDisc_ofDisc (j : (Opens sierpinski)ᵒᵖ) (hj : (j.unop : Set sierpinski).Nonempty) :
    toDisc j hj ≫ ofDisc j = 𝟙 _ := by
  ext m σ; apply Subtype.ext; funext k; exact (σ.2 hj k).symm

theorem isIso_toDisc (j : (Opens sierpinski)ᵒᵖ) (hj : (j.unop : Set sierpinski).Nonempty) :
    IsIso (toDisc j hj) :=
  ⟨ofDisc j, toDisc_ofDisc j hj, ofDisc_toDisc j hj⟩

theorem nonempty_top : ((op ⊤ : (Opens sierpinski)ᵒᵖ).unop : Set sierpinski).Nonempty :=
  ⟨True, trivial⟩

/-- The inverse of the restriction `π^* Disc(Prop) ⟶ π^* Disc({True})`. -/
def resInv : sierpinskiSheaf.obj (op openPt) ⟶ sierpinskiSheaf.obj (op ⊤) :=
  Subcomplex.homOfLE fun _ _ hσ _ => hσ ⟨True, true_mem_openPt⟩

theorem map_rTU_resInv : sierpinskiSheaf.map rTU ≫ resInv = 𝟙 _ := rfl

theorem resInv_map_rTU : resInv ≫ sierpinskiSheaf.map rTU = 𝟙 _ := rfl

instance : Mono (sierpinskiSheaf.map rUB) :=
  inferInstanceAs (Mono (Subcomplex.homOfLE (constSectionsSub_mono rUB)))

instance : IsIso (constSectionsSub (op ⊥)).ι :=
  ⟨⟨{ app _ := ↾fun σ => ⟨σ, fun ⟨_, hx⟩ => hx.elim⟩ }, rfl, rfl⟩⟩

theorem rlp_sierpinskiSheaf_bot :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (toUnit (sierpinskiSheaf.obj (op ⊥))) := by
  have e : toUnit (sierpinskiSheaf.obj (op ⊥)) = (constSectionsSub (op ⊥)).ι ≫ toUnit codisc :=
    toUnit_unique _ _
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _) rlp_codisc

open modelCategoryQuillen in
theorem kanComplex_sierpinskiSheaf (j : (Opens sierpinski)ᵒᵖ) :
    KanComplex (sierpinskiSheaf.obj j) := by
  rcases op_cases j with rfl | rfl | rfl
  · refine (isFibrant_iff _).2 ⟨?_⟩
    rw [fibrations_eq]
    intro _ _ _ hf
    simp only [J, MorphismProperty.iSup_iff] at hf
    obtain ⟨n, ⟨i⟩⟩ := hf
    exact (rlp_toUnit_iff.1 rlp_sierpinskiSheaf_bot) _ (show Mono _ from inferInstance)
  · have := isIso_toDisc (op openPt) ⟨True, true_mem_openPt⟩
    exact isFibrant_of_fibration (toDisc (op openPt) ⟨True, true_mem_openPt⟩)
  · have := isIso_toDisc (op ⊤) nonempty_top
    exact isFibrant_of_fibration (toDisc (op ⊤) nonempty_top)

theorem mem_of_nonempty {U : Opens sierpinski} {R : Set (Opens sierpinski)}
    (hR : R ⊆ Set.Iic U) (hcov : ⋃ V ∈ R, (V : Set sierpinski) = U) (hne : R.Nonempty) :
    U ∈ R := by
  have hmem : ∀ x ∈ U, ∃ V ∈ R, x ∈ V := fun x hx => by
    have : x ∈ ⋃ V ∈ R, (V : Set sierpinski) := by rw [hcov]; exact hx
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 this
    exact ⟨V, hV, hxV⟩
  rcases opens_cases U with rfl | rfl | rfl
  · obtain ⟨V, hV⟩ := hne
    rwa [← le_bot_iff.1 (hR hV)]
  · obtain ⟨V, hV, hx⟩ := hmem True true_mem_openPt
    rcases opens_cases V with rfl | rfl | rfl
    · exact hx.elim
    · exact hV
    · exact absurd (top_le_iff.1 (hR hV)) openPt_ne_top
  · obtain ⟨V, hV, hx⟩ := hmem False trivial
    rcases opens_cases V with rfl | rfl | rfl
    · exact hx.elim
    · exact absurd hx false_notMem_openPt
    · exact hV

theorem isHomotopySheaf_sierpinskiSheaf : TopCat.Presheaf.IsHomotopySheaf sierpinskiSheaf := by
  refine ⟨kanComplex_sierpinskiSheaf, fun U R hR hlow hcov => ?_⟩
  by_cases hne : R.Nonempty
  · obtain rfl : R = Set.Iic U := le_antisymm hR fun W hW => hlow hW (mem_of_nonempty hR hcov hne)
    rw [descentMap_self']; exact isWeakEquivalence_of_isIso _
  · obtain rfl := Set.not_nonempty_iff_eq_empty.1 hne
    obtain rfl : U = ⊥ := by
      apply SetLike.coe_injective; rw [← hcov]; simp
    refine isWeakEquivalence_of_toUnit _ ?_ (isWeakEquivalence_of_subsingleton _
      (subsingleton_enrichedHom _ _ fun V => subsingleton_eHom_of_isEmpty
        (isEmpty_sieveWeight_empty V)) subsingleton_unit
      fun _ => ⟨vertexOfHom (fromEmptyWeight sierpinskiSheaf)⟩)
    exact isWeakEquivalence_toUnit_of_retract _ _ (π_initialWeightLift _)
      (isWeakEquivalence_of_rlp (rlp_eHom _ rlp_sierpinskiSheaf_bot))

/-- The universal map `Map(π^* Disc, G) ⟶ Map(Disc, Γ G)` is a trivial fibration for every
sheaf `G` on the Sierpiński space: the component over `{True}` is determined by the one over `Prop`,
and the component over `∅` extends along the mono `Disc ⊆ codisc` into the trivially fibrant
`G(∅)`. -/
theorem rlp_universal (G : sierpinski.Presheaf SSet.{0})
    (hG : TopCat.Presheaf.IsHomotopySheaf G) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (enrichedHomπ SSet.{0} sierpinskiSheaf G (op ⊤) ≫
        eHomWhiskerRight SSet.{0} (ofDisc (op ⊤)) (G.obj (op ⊤))) := by
  intro A B i hi
  have hq := rlp_eHomWhiskerRight_of_mono (sierpinskiSheaf.map rUB) (rlp_sheaf_bot G hG) i hi
  refine ⟨fun {a b} sq => ?_⟩
  let b' := b ≫ eHomWhiskerRight SSet.{0} (toDisc (op ⊤) nonempty_top) (G.obj (op ⊤))
  have hb' : a ≫ enrichedHomπ SSet.{0} sierpinskiSheaf G (op ⊤) = i ≫ b' := by
    have := sq.w
    simp only [b']
    rw [← Category.assoc, ← this, Category.assoc, Category.assoc, ← eHomWhiskerRight_comp,
      toDisc_ofDisc, eHomWhiskerRight_id, Category.comp_id]
  let q' := b' ≫ eHomWhiskerLeft SSet.{0} _ (G.map rTU) ≫
    eHomWhiskerRight SSet.{0} resInv (G.obj (op openPt))
  have hpq : b' ≫ eHomWhiskerLeft SSet.{0} _ (G.map rTU) =
      q' ≫ eHomWhiskerRight SSet.{0} (sierpinskiSheaf.map rTU) _ := by
    simp only [q', Category.assoc, ← eHomWhiskerRight_comp, map_rTU_resInv, eHomWhiskerRight_id,
      Category.comp_id]
  have haU : a ≫ enrichedHomπ SSet.{0} sierpinskiSheaf G (op openPt) = i ≫ q' := by
    have e : enrichedHomπ SSet.{0} sierpinskiSheaf G (op openPt) =
        enrichedHomπ SSet.{0} sierpinskiSheaf G (op ⊤) ≫
          eHomWhiskerLeft SSet.{0} _ (G.map rTU) ≫
            eHomWhiskerRight SSet.{0} resInv (G.obj (op openPt)) := by
      rw [← Category.assoc, enrichedHom_condition SSet.{0} sierpinskiSheaf G rTU, Category.assoc,
        ← eHomWhiskerRight_comp, resInv_map_rTU, eHomWhiskerRight_id, Category.comp_id]
    rw [e, ← Category.assoc, hb', Category.assoc]
  have sq₂ : CommSq (a ≫ enrichedHomπ SSet.{0} sierpinskiSheaf G (op ⊥)) i
      (eHomWhiskerRight SSet.{0} (sierpinskiSheaf.map rUB) (G.obj (op ⊥)))
      (q' ≫ eHomWhiskerLeft SSet.{0} _ (G.map rUB)) := ⟨by
    rw [Category.assoc, ← enrichedHom_condition, ← Category.assoc, haU, Category.assoc]⟩
  refine ⟨⟨CommSq.LiftStruct.mk (endLift b' q' sq₂.lift hpq sq₂.fac_right.symm) ?_ ?_⟩⟩
  · exact endExt (by rw [Category.assoc, endLift_top, hb'])
      (by rw [Category.assoc, endLift_openPt, haU])
      (by rw [Category.assoc, endLift_bot, sq₂.fac_left])
  · rw [← Category.assoc, endLift_top, Category.assoc, ← eHomWhiskerRight_comp, ofDisc_toDisc,
      eHomWhiskerRight_id, Category.comp_id]

end Sierpinski

open Sierpinski in
/-- A non-degenerate constant sheaf: `π^* Disc` on the Sierpiński space `Prop`, whose open point
`{True}` is neither `∅` nor the whole space, at the two-point Kan complex `Disc` (`∂Δ[1]` up to
isomorphism). Sections are `Disc` over `Prop` and over `{True}` and the contractible codiscrete
simplicial set over `∅`, the unit is `Disc ≅ Γ(π^* Disc)`, and `Map(π^* Disc, G) ⟶ Map(Disc, Γ G)`
is a trivial fibration for every sheaf `G`. -/
noncomputable def sierpinskiConstantSheaf :
    TopCat.Presheaf.ConstantSheaf sierpinski Disc.{0} where
  sheaf := sierpinskiSheaf
  isHomotopySheaf := isHomotopySheaf_sierpinskiSheaf
  unit := ofDisc (op ⊤)
  isUniversal G hG := isWeakEquivalence_of_rlp (rlp_universal G hG)

end ShapeSingular.Sanity
