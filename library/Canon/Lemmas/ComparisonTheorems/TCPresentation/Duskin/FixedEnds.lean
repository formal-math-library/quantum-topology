/-
Transformations between two diagrams, and the chains of their modifications.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Edges
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.InvertibleChains
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Reading

/-!
# Transformations and chains of modifications

A chain of modifications between transformations of two diagrams of shape `K` is a map from
`K ⊗ Δ[1]` to the nerve of the chains of the bicategory, and every such map that is constant at the
ends of `Δ[1]` arises in this way.

## Main results

* `existsUnique_diagram`: a chain of modifications is one map of this kind.
* `comap_eq_constDiagram_iff`: the map is constant over a part of `K` exactly when the modifications
  are identities there.
* `exists_diagram_of_isIso`: a chain of invertible modifications is a map from `K ⊗ Δ[1] ⊗ Δ[l]` to
  the nerve of the bicategory, constant at the ends of `Δ[1]`.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategoryStruct (tensorObj)
open stdSimplex (obj₀Equiv)

namespace ComparisonTheorems.TCPresentation

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {l : SimplexCategory}

/-- The edges of the standard 1-simplex. -/
theorem edge_cases {P : ∀ {a b : (Δ[1] : SSet.{u}) _⦋0⦌}, Edge a b → Prop}
    (h₀ : P (.id (obj₀Equiv.symm 0))) (h₁ : P (.id (obj₀Equiv.symm 1))) (h : P edge₁)
    {a b : (Δ[1] : SSet.{u}) _⦋0⦌} (s : Edge a b) : P s := by
  obtain ⟨i, rfl⟩ := obj₀Equiv.symm.surjective a
  obtain ⟨j, rfl⟩ := obj₀Equiv.symm.surjective b
  have hij : i ≤ j := le_of_edge s
  obtain rfl : s = stdEdge hij := Edge.ext (stdEdge_edge s).symm
  fin_cases i <;> fin_cases j
  · exact (stdEdge_refl (n := 1) 0).symm ▸ h₀
  · exact h
  · exact absurd hij (by decide)
  · exact (stdEdge_refl (n := 1) 1).symm ▸ h₁

namespace Chains

section

variable {H H' : Diagram (tensorObj (tensorObj K Δ[1]) L) (Chains B l)}

/-- Diagrams with the same restriction to the start of `Δ[1]` have the same 1-cells there. -/
theorem map_heq_of_comap_ι₀ (h₀ : H.comap (MonoidalCategoryStruct.whiskerRight ι₀ L) =
      H'.comap (MonoidalCategoryStruct.whiskerRight ι₀ L))
    {x y : K _⦋0⦌} (e : Edge x y) {t t' : L _⦋0⦌} (f : Edge t t') :
    H.map (prodEdge (prodEdge e (.id (obj₀Equiv.symm 0))) f) ≍
      H'.map (prodEdge (prodEdge e (.id (obj₀Equiv.symm 0))) f) :=
  have hE : (prodEdge (prodEdge e (.id (obj₀Equiv.symm 0))) f).edge =
      ((prodEdge e f).map (MonoidalCategoryStruct.whiskerRight ι₀ L)).edge :=
    Prod.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl)) rfl
  (H.map_heq hE).trans ((congr_arg_heq (fun Z => Diagram.map Z (prodEdge e f)) h₀).trans
    (H'.map_heq hE).symm)

/-- Diagrams with the same restriction to the end of `Δ[1]` have the same 1-cells there. -/
theorem map_heq_of_comap_ι₁ (h₁ : H.comap (MonoidalCategoryStruct.whiskerRight ι₁ L) =
      H'.comap (MonoidalCategoryStruct.whiskerRight ι₁ L))
    {x y : K _⦋0⦌} (e : Edge x y) {t t' : L _⦋0⦌} (f : Edge t t') :
    H.map (prodEdge (prodEdge e (.id (obj₀Equiv.symm 1))) f) ≍
      H'.map (prodEdge (prodEdge e (.id (obj₀Equiv.symm 1))) f) :=
  have hE : (prodEdge (prodEdge e (.id (obj₀Equiv.symm 1))) f).edge =
      ((prodEdge e f).map (MonoidalCategoryStruct.whiskerRight ι₁ L)).edge :=
    Prod.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl)) rfl
  (H.map_heq hE).trans ((congr_arg_heq (fun Z => Diagram.map Z (prodEdge e f)) h₁).trans
    (H'.map_heq hE).symm)

/-- Diagrams of chains on `K ⊗ Δ[1] ⊗ L` with the same diagrams at all places are equal if they have
the same restrictions to the ends of `Δ[1]` and the same chains on the edges that join them. -/
theorem ext_of_ends (h : ∀ i, eval i H = eval i H')
    (h₀ : H.comap (MonoidalCategoryStruct.whiskerRight ι₀ L) =
      H'.comap (MonoidalCategoryStruct.whiskerRight ι₀ L))
    (h₁ : H.comap (MonoidalCategoryStruct.whiskerRight ι₁ L) =
      H'.comap (MonoidalCategoryStruct.whiskerRight ι₁ L))
    (hm : ∀ (x : K _⦋0⦌) (t : L _⦋0⦌), H.map (prodEdge (prodEdge (.id x) edge₁) (.id t)) ≍
      H'.map (prodEdge (prodEdge (.id x) edge₁) (.id t))) : H = H' := by
  refine ext_of_eval h fun {p q} E => ?_
  obtain ⟨⟨x, a⟩, t⟩ := p
  obtain ⟨⟨y, b⟩, t'⟩ := q
  obtain ⟨e, s, f, rfl⟩ : ∃ (e : Edge x y) (s : Edge a b) (f : Edge t t'),
    prodEdge (prodEdge e s) f = E := ⟨fstEdge (fstEdge E), sndEdge (fstEdge E), sndEdge E, rfl⟩
  induction s using edge_cases with
  | h₀ => exact map_heq_of_comap_ι₀ h₀ e f
  | h₁ => exact map_heq_of_comap_ι₁ h₁ e f
  | h =>
    exact map_heq_of_compStruct h
      (prodTriangle (prodTriangle (.compId e) (.idComp edge₁)) (.compId f))
      (map_heq_of_comap_ι₀ h₀ e f) (hm y t')

end

/-- A diagram of chains on `K ⊗ Δ[1] ⊗ L` is constant in `L` if its restrictions to the ends of
`Δ[1]` and its diagrams at all places are, for connected `L`. -/
theorem eq_comap_fst {H : Diagram (tensorObj (tensorObj K Δ[1]) L) (Chains B l)}
    {Z : Fin (l.len + 1) → Diagram (tensorObj K Δ[1]) B}
    (h : ∀ i, eval i H = (Z i).comap (CartesianMonoidalCategory.fst _ _))
    {M N : Diagram K (Chains B l)}
    (h₀ : H.comap (MonoidalCategoryStruct.whiskerRight ι₀ L) =
      M.comap (CartesianMonoidalCategory.fst _ _))
    (h₁ : H.comap (MonoidalCategoryStruct.whiskerRight ι₁ L) =
      N.comap (CartesianMonoidalCategory.fst _ _))
    {t₀ : L _⦋0⦌} (ht : ∀ t, Nonempty (Edge t₀ t)) :
    H = (H.comap (inclAt _ t₀)).comap (CartesianMonoidalCategory.fst _ _) := by
  have h' (i) : eval i H =
      eval i ((H.comap (inclAt _ t₀)).comap (CartesianMonoidalCategory.fst _ L)) := by
    change _ = ((eval i H).comap (inclAt _ t₀)).comap _
    rw [h]
    rfl
  have h₀' : H.comap (MonoidalCategoryStruct.whiskerRight ι₀ L) =
      ((H.comap (inclAt _ t₀)).comap (CartesianMonoidalCategory.fst _ L)).comap
        (MonoidalCategoryStruct.whiskerRight ι₀ L) := by
    change _ = (H.comap (MonoidalCategoryStruct.whiskerRight ι₀ L)).comap
      (CartesianMonoidalCategory.fst _ L ≫ inclAt _ t₀)
    rw [h₀]
    rfl
  have h₁' : H.comap (MonoidalCategoryStruct.whiskerRight ι₁ L) =
      ((H.comap (inclAt _ t₀)).comap (CartesianMonoidalCategory.fst _ L)).comap
        (MonoidalCategoryStruct.whiskerRight ι₁ L) := by
    change _ = (H.comap (MonoidalCategoryStruct.whiskerRight ι₁ L)).comap
      (CartesianMonoidalCategory.fst _ L ≫ inclAt _ t₀)
    rw [h₁]
    rfl
  refine ext_of_ends h' h₀' h₁' fun x t => ?_
  obtain ⟨f⟩ := ht t
  refine map_heq_of_compStruct' h'
    (prodTriangle (prodTriangle (.idComp (.id x)) (.idComp edge₁)) (.compId f))
    (map_heq_of_comap_ι₀ h₀' (.id x) f)
    (map_heq_of_compStruct h'
      (prodTriangle (prodTriangle (.idComp (.id x)) (.compId edge₁)) (.idComp f)) ?_
      (map_heq_of_comap_ι₁ h₁' (.id x) f)) rfl ?_
  · exact H.map_heq (Prod.ext rfl (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => L.map φ.op t₀)
      (Subsingleton.elim (SimplexCategory.σ 0) _)))
  · exact heq_of_eq ((H.comap (inclAt _ t₀)).map_id _).symm

end Chains

/-- The diagram of shape `Δ[1]` of a 1-cell. -/
abbrev arrowDiagram {x y : B} (f : x ⟶ y) : Diagram (Δ[1] : SSet.{u}) B :=
  (SimplexData.one (X := ![x, y]) f).toDiagram

namespace Chains

/-- The diagram at a place of a transformation of diagrams of chains. -/
theorem evalDiagram_arrowDiagram {X Y : Diagrams K (Chains B l)} (σ : X ⟶ Y)
    (i : Fin (l.len + 1)) :
    evalDiagram i (arrowDiagram.{u} σ) = arrowDiagram (evalMap i σ) := by
  refine ext_of_lt (fun a => ?_) (fun {a b} h h' => ?_) fun {a b c} _ _ h h' => by omega
  · fin_cases a <;> rfl
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    rfl

/-- Diagrams of chains on a product with the same diagrams at all places are equal if they have the
same diagram of diagrams. -/
theorem ext_of_curry {H H' : Diagram (tensorObj K L) (Chains B l)} (h : ∀ i, eval i H = eval i H')
    (hc : curry H = curry H') : H = H' := by
  refine ext_of_eval h fun {p q} E => ?_
  obtain ⟨x, a⟩ := p
  obtain ⟨y, b⟩ := q
  obtain ⟨e, s, rfl⟩ : ∃ (e : Edge x y) (s : Edge a b), prodEdge e s = E :=
    ⟨fstEdge E, sndEdge E, rfl⟩
  exact map_heq_of_compStruct h (prodTriangle (.idComp e) (.compId s))
    (congr_arg_heq (fun W : Diagram L (Diagrams K (Chains B l)) => (W.map s).app x) hc)
    (congr_arg_heq (fun W : Diagram L (Diagrams K (Chains B l)) => (W.obj b).as.map e) hc)

variable {X Y : Diagrams K B} (F : Fin (l.len + 1) ⥤ (X ⟶ Y))
  (z : Fin (l.len + 1) → Diagram (tensorObj K Δ[1]) B)
  (hz : ∀ i, curry (z i) = arrowDiagram (F.obj i))

include hz

/-- A chain of modifications between transformations is a diagram of chains. -/
theorem existsUnique_diagram : ∃! H : Diagram (tensorObj K Δ[1]) (Chains B l),
    curry H = arrowDiagram (ofChain F) ∧ ∀ i, eval i H = z i := by
  obtain ⟨H, h₁, h₂⟩ := exists_curry_eq_and_eval_eq (arrowDiagram (ofChain F)) z fun i =>
    (hz i).trans (evalDiagram_arrowDiagram (ofChain F) i).symm
  exact ⟨H, ⟨h₁, h₂⟩, fun H' ⟨h₁', h₂'⟩ =>
    ext_of_curry (fun i => (h₂' i).trans (h₂ i).symm) (h₁'.trans h₁.symm)⟩

end Chains

/-- Every diagram of shape `Δ[1]` is a 1-cell. -/
theorem exists_arrowDiagram_eq {W : Diagram (Δ[1] : SSet.{u}) B} {x y : B}
    (hx : W.obj (obj₀Equiv.symm 0) = x) (hy : W.obj (obj₀Equiv.symm 1) = y) :
    ∃ f : x ⟶ y, W = arrowDiagram f := by
  subst hx hy
  refine ⟨W.map edge₁, ext_of_lt (fun a => ?_) (fun {a b} h h' => ?_) fun _ _ h h' => by omega⟩
  · fin_cases a <;> rfl
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    rfl

/-- The diagram at the start of a diagram on a product with `Δ[1]`. -/
theorem comap_ι₀_eq (Z : Diagram (tensorObj K Δ[1]) B) :
    Z.comap ι₀ = ((curry Z).obj (obj₀Equiv.symm 0)).as :=
  Diagram.ext_heq (fun _ => rfl)
    (fun _ => Z.map_heq (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl)))
    fun _ => Z.comp_heq (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))

/-- The diagram at the end of a diagram on a product with `Δ[1]`. -/
theorem comap_ι₁_eq (Z : Diagram (tensorObj K Δ[1]) B) :
    Z.comap ι₁ = ((curry Z).obj (obj₀Equiv.symm 1)).as :=
  Diagram.ext_heq (fun _ => rfl)
    (fun _ => Z.map_heq (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl)))
    fun _ => Z.comp_heq (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))

namespace Chains

/-- Diagrams of chains on `K ⊗ Δ[1]` with the same diagrams at all places are equal if they have the
same restrictions to the ends of `Δ[1]` and the same chains on the edges that join them. -/
theorem ext_of_ends' {H H' : Diagram (tensorObj K Δ[1]) (Chains B l)}
    (h : ∀ i, eval i H = eval i H') (h₀ : H.comap ι₀ = H'.comap ι₀) (h₁ : H.comap ι₁ = H'.comap ι₁)
    (hm : ∀ x : K _⦋0⦌, H.map (prodEdge (.id x) edge₁) ≍ H'.map (prodEdge (.id x) edge₁)) :
    H = H' := by
  have H₂ := ext_of_ends (L := Δ[0]) (H := H.comap (CartesianMonoidalCategory.fst _ _))
    (H' := H'.comap (CartesianMonoidalCategory.fst _ _))
    (fun i => congrArg (Diagram.comap (CartesianMonoidalCategory.fst _ _)) (h i))
    (congrArg (Diagram.comap (CartesianMonoidalCategory.fst _ _)) h₀)
    (congrArg (Diagram.comap (CartesianMonoidalCategory.fst _ _)) h₁) fun x _ => hm x
  exact congrArg (Diagram.comap (inclAt _ (obj₀Equiv.symm 0))) H₂

/-- The 2-cells of a composite of chains are invertible if those of the chains are. -/
theorem isIso_map_of_iso {x y z : Chains B l} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (θ : f ≫ g ≅ h)
    {i j : Fin (l.len + 1)} (u : i ⟶ j) (hf : IsIso (f.map u)) (hg : IsIso (g.map u)) :
    IsIso (h.map u) := by
  have hfg : IsIso ((f ≫ g : x ⟶ z).map u) :=
    inferInstanceAs (IsIso (f.map u ▷ g.obj i ≫ f.obj j ◁ g.map u))
  exact (NatIso.isIso_map_iff θ u).1 hfg

/-- A chain of invertible modifications gives a diagram of chains of invertible 2-cells. -/
theorem isInvertible_of_curry {X Y : Diagrams K B} {F : Fin (l.len + 1) ⥤ (X ⟶ Y)}
    (hF : ∀ {i j : Fin (l.len + 1)} (u : i ⟶ j), IsIso (F.map u))
    {H : Diagram (tensorObj K Δ[1]) (Chains B l)} (hH : curry H = arrowDiagram (ofChain F)) :
    IsInvertible H := by
  have h₁ {a b : (Δ[1] : SSet.{u}) _⦋0⦌} (s : Edge a b) (x : K _⦋0⦌) {i j : Fin (l.len + 1)}
      (u : i ⟶ j) : IsIso ((((arrowDiagram (ofChain F)).map s).app x).map u) := by
    induction s using edge_cases with
    | h₀ => exact inferInstanceAs (IsIso (𝟙 (𝟙 (X.as.obj x))))
    | h₁ => exact inferInstanceAs (IsIso (𝟙 (𝟙 (Y.as.obj x))))
    | h =>
      have := hF u
      exact inferInstanceAs (IsIso ((appFunctor X Y x).map (F.map u)))
  have h₂ (b : (Δ[1] : SSet.{u}) _⦋0⦌) {x y : K _⦋0⦌} (e : Edge x y) {i j : Fin (l.len + 1)}
      (u : i ⟶ j) : IsIso ((((arrowDiagram (ofChain F)).obj b).as.map e).map u) := by
    obtain ⟨c, rfl⟩ := obj₀Equiv.symm.surjective b
    fin_cases c
    · exact inferInstanceAs (IsIso (𝟙 (X.as.map e)))
    · exact inferInstanceAs (IsIso (𝟙 (Y.as.map e)))
  rw [← hH] at h₁ h₂
  intro p q E i j u
  exact isIso_map_of_iso (H.comp (prodTriangle (.idComp (fstEdge E)) (.compId (sndEdge E)))) u
    (h₁ (sndEdge E) p.1 u) (h₂ q.2 (fstEdge E) u)

/-- A chain that is equal to a constant chain is constant. -/
theorem eq_const_of_heq {x y x' y' : Chains B l} (hx : x = x') (hy : y = y') {f : x ⟶ y}
    {f' : x' ⟶ y'} (h : f ≍ f') (hf : f' = (Functor.const _).obj (f'.obj 0)) :
    f = (Functor.const _).obj (f.obj 0) := by
  subst hx hy h
  exact hf

section

variable {X Y : Diagrams K B} {F : Fin (l.len + 1) ⥤ (X ⟶ Y)}
  {H : Diagram (tensorObj K Δ[1]) (Chains B l)} (hH : curry H = arrowDiagram (ofChain F))

include hH

/-- The start of the diagram of a chain of modifications. -/
theorem comap_ι₀_of_curry : H.comap ι₀ = constDiagram l X.as := by
  rw [comap_ι₀_eq, hH]
  rfl

/-- The end of the diagram of a chain of modifications. -/
theorem comap_ι₁_of_curry : H.comap ι₁ = constDiagram l Y.as := by
  rw [comap_ι₁_eq, hH]
  rfl

/-- The chains of 2-cells of the diagram of a chain of modifications. -/
theorem map_heq_of_curry (x : K _⦋0⦌) :
    H.map (prodEdge (.id x) edge₁) ≍ F ⋙ appFunctor X Y x :=
  congr_arg_heq (fun W : Diagram Δ[1] (Diagrams K (Chains B l)) => (W.map edge₁).app x) hH

/-- The diagram of a chain of modifications is constant over a part of `K` exactly when these
modifications are identities there. -/
theorem comap_eq_constDiagram_iff {A : SSet.{u}} (g : A ⟶ K) {Z : Diagram (tensorObj A Δ[1]) B}
    (hZ : ∀ i, (eval i H).comap (MonoidalCategoryStruct.whiskerRight g _) = Z) :
    H.comap (MonoidalCategoryStruct.whiskerRight g _) = constDiagram l Z ↔
      ∀ a : A _⦋0⦌, F ⋙ appFunctor X Y (g.app _ a) =
        (Functor.const _).obj ((F.obj 0).app (g.app _ a)) := by
  obtain rfl := hZ 0
  have h (a : A _⦋0⦌) : H.map ((prodEdge (.id a) edge₁).map
      (MonoidalCategoryStruct.whiskerRight g _)) ≍ F ⋙ appFunctor X Y (g.app _ a) :=
    have hE : ((prodEdge (.id a) edge₁).map (MonoidalCategoryStruct.whiskerRight g _)).edge =
      (prodEdge (.id (g.app _ a)) edge₁).edge := Prod.ext (σ_naturality_apply g 0 a) rfl
    (H.map_heq hE).trans (map_heq_of_curry hH _)
  have h₀ (a : A _⦋0⦌) : H.obj (g.app _ a, obj₀Equiv.symm 0) = X.as.obj (g.app _ a) :=
    congrArg (fun Z => Diagram.obj Z (g.app _ a)) (comap_ι₀_of_curry hH)
  have h₁ (a : A _⦋0⦌) : H.obj (g.app _ a, obj₀Equiv.symm 1) = Y.as.obj (g.app _ a) :=
    congrArg (fun Z => Diagram.obj Z (g.app _ a)) (comap_ι₁_of_curry hH)
  refine ⟨fun hc a => eq_const_of_heq (h₀ a).symm (h₁ a).symm (h a).symm (eq_of_heq
    (congr_arg_heq (fun Z => Diagram.map Z (prodEdge (.id a) edge₁)) hc)), fun hF => ?_⟩
  refine ext_of_ends' hZ ?_ ?_ fun a => heq_of_eq (eq_const_of_heq (h₀ a) (h₁ a) (h a) (hF a))
  · change (H.comap ι₀).comap g = constDiagram l ((eval 0 (H.comap ι₀)).comap g)
    rw [comap_ι₀_of_curry hH]
    rfl
  · change (H.comap ι₁).comap g = constDiagram l ((eval 0 (H.comap ι₁)).comap g)
    rw [comap_ι₁_of_curry hH]
    rfl

end

/-- The equation of a modification from that of a chain of 2-cells. -/
theorem eq_of_whisker_id {a b c d : B} {f : a ⟶ b} {g g' : b ⟶ d} {h h' : a ⟶ c} {k : c ⟶ d}
    {η : g ⟶ g'} {θ : h ⟶ h'} {N : f ≫ g ⟶ h ≫ k} {N' : f ≫ g' ⟶ h' ≫ k}
    (H : (𝟙 f ▷ g ≫ f ◁ η) ≫ N' = N ≫ θ ▷ k ≫ h' ◁ 𝟙 k) : f ◁ η ≫ N' = N ≫ θ ▷ k := by
  simpa using H

/-- The chain of modifications that a transformation between diagrams of constant chains is. -/
def toChain {X Y : Diagrams K B} (T : constObj l X ⟶ constObj l Y) :
    Fin (l.len + 1) ⥤ (X ⟶ Y) where
  obj i := evalMap i T
  map u := Diagrams.Modification.mk (fun x => (T.app x).map u) fun e =>
    eq_of_whisker_id ((T.naturality e).hom.naturality u)
  map_id i := Diagrams.modification_ext fun x => (T.app x).map_id i
  map_comp u v := Diagrams.modification_ext fun x => (T.app x).map_comp u v

/-- A diagram of chains on `K ⊗ Δ[1]` that is constant at the ends of `Δ[1]` is a chain of
modifications. -/
theorem exists_curry_eq_ofChain {X Y : Diagrams K B} {H : Diagram (tensorObj K Δ[1]) (Chains B l)}
    (h₀ : H.comap ι₀ = constDiagram l X.as) (h₁ : H.comap ι₁ = constDiagram l Y.as) :
    ∃ F : Fin (l.len + 1) ⥤ (X ⟶ Y), curry H = arrowDiagram (ofChain F) := by
  obtain ⟨T, hT⟩ := exists_arrowDiagram_eq (W := curry H) (x := constObj l X) (y := constObj l Y)
    (congrArg Diagrams.mk ((comap_ι₀_eq H).symm.trans h₀))
    (congrArg Diagrams.mk ((comap_ι₁_eq H).symm.trans h₁))
  exact ⟨toChain T, hT⟩

/-- A chain of invertible modifications between transformations, given by diagrams `z i` on
`K ⊗ Δ[1]`, is a diagram on `K ⊗ Δ[1] ⊗ Δ[l]` that is constant at the ends of `Δ[1]`, and over the
vertices of `K` where the modifications are identities. -/
theorem exists_diagram_of_isIso {X Y : Diagrams K B} {F : Fin (l.len + 1) ⥤ (X ⟶ Y)}
    (hF : ∀ {i j : Fin (l.len + 1)} (u : i ⟶ j), IsIso (F.map u))
    {z : Fin (l.len + 1) → Diagram (tensorObj K Δ[1]) B}
    (hz : ∀ i, curry (z i) = arrowDiagram (F.obj i)) :
    ∃ H : Diagram (tensorObj (tensorObj K Δ[1]) Δ[l.len]) B,
      (∀ i, H.comap (inclAt _ (obj₀Equiv.symm i)) = z i) ∧
      H.comap (MonoidalCategoryStruct.whiskerRight ι₀ _) =
        X.as.comap (CartesianMonoidalCategory.fst _ _) ∧
      H.comap (MonoidalCategoryStruct.whiskerRight ι₁ _) =
        Y.as.comap (CartesianMonoidalCategory.fst _ _) ∧
      ∀ {A : SSet.{u}} (g : A ⟶ K) {Z : Diagram (tensorObj A Δ[1]) B},
        (∀ i, (z i).comap (MonoidalCategoryStruct.whiskerRight g _) = Z) →
        (∀ a : A _⦋0⦌, F ⋙ appFunctor X Y (g.app _ a) =
          (Functor.const _).obj ((F.obj 0).app (g.app _ a))) →
        H.comap (MonoidalCategoryStruct.whiskerRight (MonoidalCategoryStruct.whiskerRight g _) _) =
          Z.comap (CartesianMonoidalCategory.fst _ _) := by
  obtain ⟨H, ⟨h₁, h₂⟩, -⟩ := existsUnique_diagram F z hz
  have hH : IsInvertible H := isInvertible_of_curry hF h₁
  exact ⟨spread hH, fun i => (comap_inclAt_spread hH i).trans (h₂ i),
    comap_spread hH (comap_ι₀_of_curry h₁), comap_spread hH (comap_ι₁_of_curry h₁),
    fun g _ hZ hF => comap_spread hH ((comap_eq_constDiagram_iff h₁ g
      fun i => (congrArg _ (h₂ i)).trans (hZ i)).2 hF)⟩

/-- Chains of length zero with the same 1-cell are equal. -/
theorem heq_of_obj_zero {x y x' y' : Chains B ⦋0⦌} (hx : x = x') (hy : y = y') {f : x ⟶ y}
    {f' : x' ⟶ y'} (h : f.obj 0 ≍ f'.obj 0) : f ≍ f' := by
  subst hx hy
  have h' (i : Fin 1) : f.obj i = f'.obj i := by
    rw [Subsingleton.elim i 0]
    exact eq_of_heq h
  refine heq_of_eq (CategoryTheory.Functor.hext h' fun i j u => ?_)
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  obtain rfl : u = 𝟙 i := Subsingleton.elim _ _
  rw [f.map_id, f'.map_id, h']

/-- The diagrams of chains of length zero are the diagrams. -/
theorem eval_bijective : Function.Bijective (eval (K := K) (B := B) (l := ⦋0⦌) 0) := by
  refine ⟨fun H H' h => ?_, fun X => ⟨constDiagram ⦋0⦌ X, rfl⟩⟩
  have h' (i : Fin 1) : eval (l := ⦋0⦌) i H = eval i H' := by
    rw [Subsingleton.elim i 0]
    exact h
  exact ext_of_eval h' fun {x y} e => heq_of_obj_zero (obj_eq h' x) (obj_eq h' y)
    (congr_arg_heq (fun Z : Diagram K B => Z.map e) h)

end Chains

end ComparisonTheorems.TCPresentation
