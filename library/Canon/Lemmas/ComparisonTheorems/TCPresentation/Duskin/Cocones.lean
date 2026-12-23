/-
Extension of 2-cells between the cocones under a diagram in a bicategory.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Transformation

/-!
# Cocones under a diagram in a bicategory

A transformation from a diagram `X` to a constant diagram is a cocone under `X`.  A 2-cell between
the 1-cells of two cocones at a vertex to which every vertex is joined extends to all vertices as
soon as it does not matter along which edges it is moved.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.Diagrams.const K Z`: the constant diagram.
* `ComparisonTheorems.TCPresentation.Diagrams.leg`, `ComparisonTheorems.TCPresentation.Diagrams.cell`: the
  1-cell of a cocone at a vertex and its 2-cell on an edge.
* `ComparisonTheorems.TCPresentation.Diagrams.transport`: the 2-cell at the start of an edge that belongs
  to a 2-cell at its end.
* `ComparisonTheorems.TCPresentation.Diagrams.existsUnique_hom`: extension of a 2-cell at one vertex.
* `ComparisonTheorems.TCPresentation.Diagrams.existsUnique_hom_nerve`: the case of a diagram on a
  category.
-/

universe u u' v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation.Diagrams

variable {B : Type v} [Bicategory.{w, w'} B]

/-- The constant diagram. -/
def const (K : SSet.{u}) (Z : B) : Diagrams K B where
  as :=
    { obj _ := Z
      map _ := 𝟙 Z
      comp _ := λ_ (𝟙 Z)
      map_id _ := rfl
      comp_idComp _ := (Category.id_comp _).symm
      comp_compId _ := unitors_equal.trans (Category.id_comp _).symm
      comp_assoc _ _ _ _ _ _ _ _ _ := by bicategory }

variable {K : SSet.{u}} {X : Diagrams K B} {Z : B}

/-- The 1-cell of a cocone at a vertex. -/
def leg (F : X ⟶ const K Z) (x : K _⦋0⦌) : X.as.obj x ⟶ Z :=
  F.app x

/-- The 2-cell of a cocone on an edge. -/
def cell (F : X ⟶ const K Z) {x y : K _⦋0⦌} (e : Edge x y) : X.as.map e ≫ leg F y ≅ leg F x :=
  (F.naturality e : X.as.map e ≫ leg F y ≅ leg F x ≫ 𝟙 Z) ≪≫ ρ_ (leg F x)

section

variable (F : X ⟶ const K Z)

/-- The 2-cells of a cocone on the edges of a triangle are compatible. -/
theorem cell_comp {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) :
    (X.as.comp t).hom ▷ leg F z ≫ (cell F g).hom =
      (α_ _ _ _).hom ≫ X.as.map e ◁ (cell F f).hom ≫ (cell F e).hom := by
  have key : ∀ (ng : X.as.map g ≫ leg F z ≅ leg F x ≫ 𝟙 Z)
      (nf : X.as.map f ≫ leg F z ≅ leg F y ≫ 𝟙 Z) (ne : X.as.map e ≫ leg F y ≅ leg F x ≫ 𝟙 Z),
      (X.as.comp t).hom ▷ leg F z ≫ ng.hom =
        (α_ _ _ _).hom ≫ X.as.map e ◁ nf.hom ≫ (α_ _ _ _).inv ≫
          ne.hom ▷ 𝟙 Z ≫ (α_ _ _ _).hom ≫ leg F x ◁ (λ_ (𝟙 Z)).hom →
      (X.as.comp t).hom ▷ leg F z ≫ (ng ≪≫ ρ_ (leg F x)).hom =
        (α_ _ _ _).hom ≫ X.as.map e ◁ (nf ≪≫ ρ_ (leg F y)).hom ≫
          (ne ≪≫ ρ_ (leg F x)).hom := by
    intro ng nf ne h
    simp only [Iso.trans_hom]
    rw [reassoc_of% h]
    bicategory
  exact key (F.naturality g) (F.naturality f) (F.naturality e) (F.naturality_comp t)

/-- The 2-cell of a cocone on a degenerate edge. -/
theorem cell_id (x : K _⦋0⦌) :
    (cell F (.id x)).hom = eqToHom (by rw [X.as.map_id]) ≫ (λ_ (leg F x)).hom := by
  have key : ∀ {f : X.as.obj x ⟶ X.as.obj x} (hf : f = 𝟙 _) (c : f ≫ f ≅ f)
      (d : f ≫ leg F x ≅ leg F x), c.hom = eqToHom (by rw [hf]) ≫ (λ_ f).hom →
      c.hom ▷ leg F x ≫ d.hom = (α_ f f (leg F x)).hom ≫ f ◁ d.hom ≫ d.hom →
      d.hom = eqToHom (by rw [hf]) ≫ (λ_ (leg F x)).hom := by
    rintro f rfl c d hc h
    simp only [eqToHom_refl, Category.id_comp] at hc ⊢
    rw [hc, ← cancel_mono d.inv] at h
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
    rw [unitors_equal, ← triangle, cancel_epi] at h
    have h' := congrArg (fun η => (λ_ _).inv ≫ η ≫ (λ_ _).hom) h
    simp only [id_whiskerLeft, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
      Category.comp_id] at h'
    exact h'.symm
  exact key (X.as.map_id x) (X.as.comp (.idComp (.id x))) (cell F (.id x))
    (X.as.comp_idComp (.id x)) (cell_comp F (.idComp (.id x)))

end

variable {F G : X ⟶ const K Z}

/-- A 2-cell at every vertex is a modification of cocones if it is compatible with the 2-cells on
the edges. -/
def cellMod (α : ∀ x, leg F x ⟶ leg G x)
    (h : ∀ {x y : K _⦋0⦌} (e : Edge x y),
      X.as.map e ◁ α y ≫ (cell G e).hom = (cell F e).hom ≫ α x) : F ⟶ G where
  app := α
  naturality {x y} e := by
    have key : ∀ (nF : X.as.map e ≫ leg F y ≅ leg F x ≫ 𝟙 Z)
        (nG : X.as.map e ≫ leg G y ≅ leg G x ≫ 𝟙 Z),
        X.as.map e ◁ α y ≫ (nG ≪≫ ρ_ (leg G x)).hom = (nF ≪≫ ρ_ (leg F x)).hom ≫ α x →
        X.as.map e ◁ α y ≫ nG.hom = nF.hom ≫ α x ▷ 𝟙 Z := by
      intro nF nG h
      rw [← cancel_mono (ρ_ (leg G x)).hom]
      simpa using h
    exact key (F.naturality e) (G.naturality e) (h e)

/-- The 2-cells of a modification of cocones at the ends of an edge are compatible. -/
theorem comm (α : F ⟶ G) {x y : K _⦋0⦌} (e : Edge x y) :
    X.as.map e ◁ (α.app y : leg F y ⟶ leg G y) ≫ (cell G e).hom =
      (cell F e).hom ≫ (α.app x : leg F x ⟶ leg G x) := by
  have key : ∀ (nF : X.as.map e ≫ leg F y ≅ leg F x ≫ 𝟙 Z)
      (nG : X.as.map e ≫ leg G y ≅ leg G x ≫ 𝟙 Z) (a : leg F x ⟶ leg G x)
      (b : leg F y ⟶ leg G y), X.as.map e ◁ b ≫ nG.hom = nF.hom ≫ a ▷ 𝟙 Z →
      X.as.map e ◁ b ≫ (nG ≪≫ ρ_ (leg G x)).hom = (nF ≪≫ ρ_ (leg F x)).hom ≫ a := by
    intro nF nG a b h
    simp only [Iso.trans_hom]
    rw [reassoc_of% h]
    simp
  exact key (F.naturality e) (G.naturality e) (α.app x) (α.app y) (α.naturality e)

/-- The 2-cell at the start of an edge that belongs to a 2-cell at its end. -/
def transport (F G : X ⟶ const K Z) {x y : K _⦋0⦌} (e : Edge x y) (θ : leg F y ⟶ leg G y) :
    leg F x ⟶ leg G x :=
  (cell F e).inv ≫ X.as.map e ◁ θ ≫ (cell G e).hom

/-- A morphism of cocones at the start of an edge belongs to the one at its end. -/
theorem transport_app (α : F ⟶ G) {x y : K _⦋0⦌} (e : Edge x y) :
    transport F G e (α.app y) = α.app x :=
  (Iso.inv_comp_eq _).2 (comm α e)

/-- Along a degenerate edge nothing changes. -/
theorem transport_id (x : K _⦋0⦌) (θ : leg F x ⟶ leg G x) : transport F G (.id x) θ = θ := by
  have key : ∀ {f : X.as.obj x ⟶ X.as.obj x} (hf : f = 𝟙 _) (c : f ≫ leg F x ≅ leg F x)
      (d : f ≫ leg G x ≅ leg G x), c.hom = eqToHom (by rw [hf]) ≫ (λ_ _).hom →
      d.hom = eqToHom (by rw [hf]) ≫ (λ_ _).hom → c.inv ≫ f ◁ θ ≫ d.hom = θ := by
    rintro f rfl c d hc hd
    rw [Iso.inv_comp_eq, hc, hd]
    simp
  exact key (X.as.map_id x) _ _ (cell_id F x) (cell_id G x)

/-- Transport along the edges of a triangle. -/
theorem transport_transport {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) (θ : leg F z ⟶ leg G z) :
    transport F G e (transport F G f θ) = transport F G g θ := by
  have hF := cell_comp F t
  have hG := cell_comp G t
  simp only [transport]
  rw [← cancel_epi (cell F g).hom, ← cancel_epi ((X.as.comp t).hom ▷ leg F z),
    Iso.hom_inv_id_assoc, ← whisker_exchange_assoc, hG, reassoc_of% hF]
  simp

/-- **Extension of a 2-cell between cocones.**  Let every vertex be joined to `p` by an edge, and
let edges to `p` have composites.  A 2-cell between the 1-cells of two cocones at `p` extends to
exactly one modification as soon as its transports along any two edges with the same start agree. -/
theorem existsUnique_hom (p : K _⦋0⦌) (hp : ∀ x, Nonempty (Edge x p))
    (hc : ∀ {x y : K _⦋0⦌} (e : Edge x y) (f : Edge y p), ∃ g : Edge x p,
      Nonempty (Edge.CompStruct e f g)) (θ : leg F p ⟶ leg G p)
    (hθ : ∀ (x : K _⦋0⦌) (e f : Edge x p), transport F G e θ = transport F G f θ) :
    ∃! α : F ⟶ G, α.app p = θ := by
  refine ⟨cellMod (fun x => transport F G (hp x).some θ) fun {x y} e => ?_, ?_, fun α hα => ?_⟩
  · obtain ⟨g, ⟨t⟩⟩ := hc e (hp y).some
    rw [← Iso.inv_comp_eq]
    exact (transport_transport t θ).trans (hθ _ _ _)
  · exact (hθ _ _ (.id p)).trans (transport_id p θ)
  · ext x
    exact (transport_app α (hp x).some).symm.trans (by rw [hα]; rfl)

section

variable {C : Type u} [Category.{u'} C] {X : Diagrams (nerve C) B} {Z : B}
  {F G : X ⟶ const (nerve C) Z}

/-- **Extension of a 2-cell between cocones under a diagram on a category.**  Let every object map
to `p`, and let any two maps to `p` with the same source be composites of one map to `q` with `d` or
with `d'`.  A 2-cell at `p` whose transports along `d` and `d'` agree extends to exactly one
modification. -/
theorem existsUnique_hom_nerve {p q : C} {d d' : q ⟶ p} (hp : ∀ x : C, Nonempty (x ⟶ p))
    (hd : ∀ {x : C} (f f' : x ⟶ p), ∃ h : x ⟶ q, (h ≫ d = f ∨ h ≫ d' = f) ∧
      (h ≫ d = f' ∨ h ≫ d' = f'))
    (θ : leg F (nerveEquiv.symm p) ⟶ leg G (nerveEquiv.symm p))
    (hθ : transport F G (nerve.edgeMk d) θ = transport F G (nerve.edgeMk d') θ) :
    ∃! α : F ⟶ G, α.app (nerveEquiv.symm p) = θ := by
  refine existsUnique_hom _ (fun x => ?_) (fun {x y} e f => ?_) θ fun x e f => ?_
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    exact (hp x).map nerve.edgeMk
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨e, rfl⟩ := nerve.edgeMk_surjective e
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
    exact ⟨_, (nerve.nonempty_compStruct_iff e f _).2 rfl⟩
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨e, rfl⟩ := nerve.edgeMk_surjective e
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
    obtain ⟨h, he, hf⟩ := hd e f
    have key : ∀ e : x ⟶ p, h ≫ d = e ∨ h ≫ d' = e → transport F G (nerve.edgeMk e) θ =
        transport F G (nerve.edgeMk h) (transport F G (nerve.edgeMk d) θ) := by
      rintro _ (rfl | rfl)
      · exact (transport_transport ((nerve.nonempty_compStruct_iff h d _).2 rfl).some θ).symm
      · rw [hθ]
        exact (transport_transport ((nerve.nonempty_compStruct_iff h d' _).2 rfl).some θ).symm
    exact (key e he).trans (key f hf).symm

end

end ComparisonTheorems.TCPresentation.Diagrams
