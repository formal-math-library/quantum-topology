/-
Diagrams on a product from diagrams of diagrams.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Currying

/-!
# Diagrams on a product from diagrams of diagrams

A diagram of shape `L` in the bicategory of diagrams of shape `K` comes from a diagram of shape
`K ⊗ L`, which is unique once the 1-cells on the diagonals of the squares are chosen.  These can be
chosen freely, except at the edges that are degenerate in one factor.

* `ComparisonTheorems.TCPresentation.Choices`: choices on the diagonals.
* `ComparisonTheorems.TCPresentation.Choices.uncurry`: the diagram on the product.
* `ComparisonTheorems.TCPresentation.exists_curry_eq`: extension from a subcomplex of `L`.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategoryStruct (tensorObj)

namespace ComparisonTheorems.TCPresentation

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B]

variable (W : Diagram L (Diagrams K B))

/-- Choices of composites of the two sides of the squares of a diagram of diagrams. -/
structure Choices where
  /-- The composite. -/
  map {x y : K _⦋0⦌} (e : Edge x y) {l m : L _⦋0⦌} (a : Edge l m) :
    (W.obj l).as.obj x ⟶ (W.obj m).as.obj y
  /-- The comparison with the composite in the bicategory. -/
  iso {x y : K _⦋0⦌} (e : Edge x y) {l m : L _⦋0⦌} (a : Edge l m) :
    (W.map a).app x ≫ (W.obj m).as.map e ≅ map e a
  /-- The choice at an edge of the second factor. -/
  map_id_left (x : K _⦋0⦌) {l m : L _⦋0⦌} (a : Edge l m) : map (.id x) a = (W.map a).app x
  /-- The choice at an edge of the first factor. -/
  map_id_right {x y : K _⦋0⦌} (e : Edge x y) (l : L _⦋0⦌) : map e (.id l) = (W.obj l).as.map e
  /-- The comparison at an edge of the second factor is a right unitor. -/
  iso_id_left (x : K _⦋0⦌) {l m : L _⦋0⦌} (a : Edge l m) :
    (iso (.id x) a).hom = eqToHom (by rw [(W.obj m).as.map_id]) ≫ (ρ_ ((W.map a).app x)).hom ≫
      eqToHom (map_id_left x a).symm
  /-- The comparison at an edge of the first factor is a left unitor. -/
  iso_id_right {x y : K _⦋0⦌} (e : Edge x y) (l : L _⦋0⦌) :
    (iso e (.id l)).hom = eqToHom (by rw [W.map_id]; rfl) ≫ (λ_ ((W.obj l).as.map e)).hom ≫
      eqToHom (map_id_right e l).symm

/-- The 2-cell of a pair of triangles. -/
def pasted {x y z : K _⦋0⦌} {l m n : L _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) {a : Edge l m} {b : Edge m n} {c : Edge l n}
    (T : Edge.CompStruct a b c) :
    ((W.map a).app x ≫ (W.obj m).as.map e) ≫ ((W.map b).app y ≫ (W.obj n).as.map f) ≅
      (W.map c).app x ≫ (W.obj n).as.map g :=
  paste ((W.map a).app x) ((W.map b).naturality e) (Diagrams.isoApp (W.comp T) x)
    ((W.obj n).as.comp t)

/-- The composite 2-cells on the faces of a tetrahedron are compatible. -/
theorem pasted_assoc {x y z w : K _⦋0⦌} {xy : Edge x y} {yz : Edge y z} {zw : Edge z w}
    {xz : Edge x z} {yw : Edge y w} {xw : Edge x w} {t₀ : Edge.CompStruct yz zw yw}
    {t₁ : Edge.CompStruct xz zw xw} {t₂ : Edge.CompStruct xy yw xw} {t₃ : Edge.CompStruct xy yz xz}
    {a b c d : L _⦋0⦌} {ab : Edge a b} {bc : Edge b c} {cd : Edge c d}
    {ac : Edge a c} {bd : Edge b d} {ad : Edge a d} {T₀ : Edge.CompStruct bc cd bd}
    {T₁ : Edge.CompStruct ac cd ad} {T₂ : Edge.CompStruct ab bd ad} {T₃ : Edge.CompStruct ab bc ac}
    (h : AreFaces t₀ t₁ t₂ t₃) (H : AreFaces T₀ T₁ T₂ T₃) :
    (pasted W t₃ T₃).hom ▷ _ ≫ (pasted W t₁ T₁).hom =
      (α_ _ _ _).hom ≫ _ ◁ (pasted W t₀ T₀).hom ≫ (pasted W t₂ T₂).hom :=
  paste_assoc _ _ _ _ _ _ _ (Diagrams.isoApp (W.comp T₀) x) _ _ _ _ _ _ _
    (comp_assoc_of_areFaces _ h)
    (congrArg (fun α => Diagrams.Modification.app α x) (comp_assoc_of_areFaces W H))
    ((W.map cd).naturality_comp t₃) ((W.comp T₀).hom.naturality xy)

namespace Choices

/-- The 1-cells of the transformation on a degenerate edge are identities. -/
theorem map_id_app (W : Diagram L (Diagrams K B)) (l : L _⦋0⦌) (x : K _⦋0⦌) :
    (W.map (.id l)).app x = 𝟙 ((W.obj l).as.obj x) :=
  congrArg (fun σ => Diagrams.Trans.app σ x) (W.map_id l)

/-- The 2-cells on a triangle that is degenerate at its first edge are left unitors. -/
theorem comp_idComp_app (W : Diagram L (Diagrams K B)) {l m : L _⦋0⦌} (a : Edge l m) (x : K _⦋0⦌) :
    (Diagrams.isoApp (W.comp (.idComp a)) x).hom = eqToHom (by rw [Diagrams.comp_app, map_id_app]) ≫
      (λ_ ((W.map a).app x)).hom := by
  have h := congrArg (fun α => Diagrams.Modification.app α x) (W.comp_idComp a)
  rw [Diagrams.comp_app', Diagrams.eqToHom_app] at h
  exact h

/-- The 2-cells on a triangle that is degenerate at its second edge are right unitors. -/
theorem comp_compId_app (W : Diagram L (Diagrams K B)) {l m : L _⦋0⦌} (a : Edge l m) (x : K _⦋0⦌) :
    (Diagrams.isoApp (W.comp (.compId a)) x).hom = eqToHom (by rw [Diagrams.comp_app, map_id_app]) ≫
      (ρ_ ((W.map a).app x)).hom := by
  have h := congrArg (fun α => Diagrams.Modification.app α x) (W.comp_compId a)
  rw [Diagrams.comp_app', Diagrams.eqToHom_app] at h
  exact h

variable {W} (G : Choices W)

/-- The 2-cell on a triangle of the product. -/
def comp {x y z : K _⦋0⦌} {l m n : L _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) {a : Edge l m} {b : Edge m n} {c : Edge l n}
    (T : Edge.CompStruct a b c) : G.map e a ≫ G.map f b ≅ G.map g c :=
  conj (G.iso e a) (G.iso f b) (G.iso g c) (pasted W t T)

/-- The 2-cell on a triangle of the first factor. -/
theorem comp_right {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) (l : L _⦋0⦌) :
    (G.comp t (.idComp (.id l))).hom = eqToHom (by rw [G.map_id_right, G.map_id_right]) ≫
      ((W.obj l).as.comp t).hom ≫ eqToHom (G.map_id_right g l).symm :=
  conj_paste_right (map_id_app W l x) (map_id_app W l y) (G.map_id_right e l) (G.map_id_right f l)
    (G.map_id_right g l) _ (Diagrams.naturality_of_eq_id (W.map_id l) e) (comp_idComp_app W _ _)
    (G.iso_id_right e l) (G.iso_id_right f l) (G.iso_id_right g l)

/-- The 2-cell on a triangle of the second factor. -/
theorem comp_left {l m n : L _⦋0⦌} {a : Edge l m} {b : Edge m n} {c : Edge l n}
    (T : Edge.CompStruct a b c) (x : K _⦋0⦌) :
    (G.comp (.idComp (.id x)) T).hom = eqToHom (by rw [G.map_id_left, G.map_id_left]; rfl) ≫
      (W.comp T).hom.app x ≫ eqToHom (G.map_id_left x c).symm :=
  conj_paste_left ((W.obj m).as.map_id x) ((W.obj n).as.map_id x) (G.map_id_left x a)
    (G.map_id_left x b) (G.map_id_left x c) (Diagrams.isoApp (W.comp T) x)
    (Diagrams.naturality_id (W.map b) x) ((W.obj n).as.comp_idComp _)
    (G.iso_id_left x a) (G.iso_id_left x b) (G.iso_id_left x c)

/-- The 2-cell on the triangle that goes along the first factor first. -/
theorem comp_compId_idComp {x y : K _⦋0⦌} (e : Edge x y) {l m : L _⦋0⦌} (a : Edge l m) :
    (G.comp (.compId e) (.idComp a)).hom = eqToHom (by rw [G.map_id_left, G.map_id_right]) ≫
      ((W.map a).naturality e).hom ≫ (G.iso e a).hom :=
  conj_paste_compId (map_id_app W l x) ((W.obj m).as.map_id y) (G.map_id_right e l)
    (G.map_id_left y a) _ (comp_idComp_app W a x) ((W.obj m).as.comp_compId e)
    (G.iso_id_right e l) (G.iso_id_left y a)

/-- The 2-cell on the triangle that goes along the second factor first. -/
theorem comp_idComp_compId {x y : K _⦋0⦌} (e : Edge x y) {l m : L _⦋0⦌} (a : Edge l m) :
    (G.comp (.idComp e) (.compId a)).hom = eqToHom (by rw [G.map_id_left, G.map_id_right]) ≫
      (G.iso e a).hom := by
  refine conj_paste_idComp ((W.obj m).as.map_id x) (map_id_app W m x) (map_id_app W m x)
    ((W.obj m).as.map_id x) (G.map_id_left x a) (G.map_id_right e m) ?_ (comp_compId_app W a x)
    ((W.obj m).as.comp_idComp e) (G.iso_id_left x a) (G.iso_id_right e m)
  rw [Diagrams.naturality_of_eq_id (W.map_id m) (.id x)]
  exact unitors_eq_eqToHom ((W.obj m).as.map_id x) _ _

/-- The diagram on the product of a diagram of diagrams. -/
def uncurry : Diagram (tensorObj K L) B :=
  diagramOfVertices (fun p => (W.obj p.2).as.obj p.1)
    (fun E => G.map (fstEdge E) (sndEdge E)) (fun T => G.comp (fstTriangle T) (sndTriangle T))
    (fun p => (G.map_id_left p.1 (.id p.2)).trans (map_id_app W p.2 p.1))
    (fun p => (G.comp_right (.idComp (.id p.1)) p.2).trans (by
      rw [(W.obj p.2).as.comp_idComp]
      exact eqToHom_leftUnitor_eqToHom (G.map_id_right (.id p.1) p.2)
        ((W.obj p.2).as.map_id p.1) _))
    fun t₀ t₁ t₂ t₃ ⟨s, h₀, h₁, h₂, h₃⟩ => conj_assoc _ _ _ _ _ _ (pasted_assoc W
      ⟨s.1, congrArg Prod.fst h₀, congrArg Prod.fst h₁, congrArg Prod.fst h₂, congrArg Prod.fst h₃⟩
      ⟨s.2, congrArg Prod.snd h₀, congrArg Prod.snd h₁, congrArg Prod.snd h₂, congrArg Prod.snd h₃⟩)

/-- The diagram of diagrams is recovered from the diagram on the product. -/
theorem curry_uncurry : curry G.uncurry = W := by
  have hobj (l : L _⦋0⦌) : Curry.obj G.uncurry l = W.obj l :=
    congrArg Diagrams.mk (Diagram.ext_heq (fun _ => rfl)
      (fun e => heq_of_eq (G.map_id_right e l)) fun {x y z e f g} t =>
        iso_heq_of_hom_eq (congrArg₂ (· ≫ ·) (G.map_id_right e l) (G.map_id_right f l))
          (G.map_id_right g l) (G.comp_right t l))
  have hmap {l m : L _⦋0⦌} (a : Edge l m) : Curry.map G.uncurry a ≍ W.map a :=
    Diagrams.trans_heq (hobj l) (hobj m) (fun x => heq_of_eq (G.map_id_left x a)) fun {x y} e =>
      iso_heq_of_hom_eq (congrArg₂ (· ≫ ·) (G.map_id_right e l) (G.map_id_left y a))
        (congrArg₂ (· ≫ ·) (G.map_id_left x a) (G.map_id_right e m)) (by
          change (G.comp (.compId e) (.idComp a)).hom ≫ (G.comp (.idComp e) (.compId a)).inv = _
          rw [Iso.comp_inv_eq, comp_compId_idComp, comp_idComp_compId]
          simp)
  exact Diagram.ext_heq hobj hmap fun T => Diagrams.iso_heq (hobj _) (hobj _) (hobj _) (hmap _)
    (hmap _) (hmap _) fun x =>
      iso_heq_of_hom_eq (congrArg₂ (· ≫ ·) (G.map_id_left x _) (G.map_id_left x _))
        (G.map_id_left x _) (G.comp_left T x)

/-- The choices that a diagram on a product makes. -/
@[simps]
def ofDiagram (Z : Diagram (tensorObj K L) B) : Choices (curry Z) where
  map e _ _ a := Z.map (prodEdge e a)
  iso e _ _ a := Z.comp (prodTriangle (.idComp e) (.compId a))
  map_id_left _ _ _ _ := rfl
  map_id_right _ _ := rfl
  iso_id_left x l m a := by
    have h := Z.comp_compId (prodEdge (.id x) a)
    rw [← prodTriangle_compId, compId_id] at h
    exact h.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  iso_id_right e l := by
    rw [compId_id]
    exact (Z.comp_idComp (prodEdge e (.id l))).trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- A diagram on a product is recovered from its diagram of diagrams and its choices. -/
theorem uncurry_ofDiagram (Z : Diagram (tensorObj K L) B) : (ofDiagram Z).uncurry = Z :=
  Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun T => heq_of_eq
    (conj_paste_of_faces
      (comp_assoc_of_areFaces Z (.prod (areFaces₀ (fstTriangle T)) (areFaces₁ (sndTriangle T))))
      (comp_assoc_of_areFaces Z (.prod (areFaces₁ (fstTriangle T)) (areFaces₀ (.compId _))))
      (comp_assoc_of_areFaces Z (.prod (areFaces₀ (fstTriangle T)) (areFaces₁ (.compId _))))
      (comp_assoc_of_areFaces Z (.prod (areFaces₀ (.idComp _)) (areFaces₂ (sndTriangle T)))))

/-- A diagram on a product comes from choices for its diagram of diagrams. -/
theorem exists_uncurry_eq (Z : Diagram (tensorObj K L) B) (h : curry Z = W) :
    ∃ G : Choices W, G.uncurry = Z := by
  subst h
  exact ⟨.ofDiagram Z, uncurry_ofDiagram Z⟩

/-- The prescribed choice at an edge of the first factor, for another name of the vertex. -/
theorem iso_of_eq_id {x y : K _⦋0⦌} (e : Edge x y) {l : L _⦋0⦌} {a : Edge l l} (ha : a = .id l)
    {p q : (W.obj l).as.obj x ⟶ (W.obj l).as.obj y} (hp : _ = p) (hq : G.map e a = q)
    (h : p = 𝟙 _ ≫ (W.obj l).as.map e) (h' : (W.obj l).as.map e = q) :
    eqToHom hp.symm ≫ (G.iso e a).hom ≫ eqToHom hq =
      eqToHom h ≫ (λ_ ((W.obj l).as.map e)).hom ≫ eqToHom h' := by
  subst ha hp hq
  rw [G.iso_id_right]
  simp

/-- The restriction of choices along a map of the second factor. -/
@[simps]
def comap {L' : SSet.{u}} (f : L' ⟶ L) : Choices (W.comap f) where
  map e _ _ a := G.map e (a.map f)
  iso e _ _ a := G.iso e (a.map f)
  map_id_left x _ _ a := G.map_id_left x _
  map_id_right e l := by rw [Edge.map_id, G.map_id_right]; rfl
  iso_id_left x l m a := G.iso_id_left x _
  iso_id_right e l := by
    have h := G.iso_of_eq_id e (Edge.map_id l f) rfl rfl (by
      rw [Edge.map_id, W.map_id]; rfl) (by rw [Edge.map_id, G.map_id_right])
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h

variable (W) in
/-- The possible choices at an edge of the product. -/
abbrev Cell {x y : K _⦋0⦌} (e : Edge x y) {l m : L _⦋0⦌} (a : Edge l m) :=
  (g : (W.obj l).as.obj x ⟶ (W.obj m).as.obj y) ×' ((W.map a).app x ≫ (W.obj m).as.map e ≅ g)

variable (W) in
/-- The prescribed choices at the edges that are degenerate in one of the factors. -/
inductive IsNormal : ∀ {x y : K _⦋0⦌} (e : Edge x y) {l m : L _⦋0⦌} (a : Edge l m),
    Cell W e a → Prop
  | left (x : K _⦋0⦌) {l m : L _⦋0⦌} (a : Edge l m) : IsNormal (.id x) a
      ⟨(W.map a).app x, eqToIso (by rw [(W.obj m).as.map_id]) ≪≫ ρ_ ((W.map a).app x)⟩
  | right {x y : K _⦋0⦌} (e : Edge x y) (l : L _⦋0⦌) : IsNormal e (.id l)
      ⟨(W.obj l).as.map e, eqToIso (by rw [map_id_app]) ≪≫ λ_ ((W.obj l).as.map e)⟩

/-- There is at most one prescribed choice at an edge. -/
theorem IsNormal.unique {x y : K _⦋0⦌} {e : Edge x y} {l m : L _⦋0⦌} {a : Edge l m}
    {c c' : Cell W e a} (h : IsNormal W e a c) (h' : IsNormal W e a c') : c = c' := by
  cases h with
  | left x =>
    cases h' with
    | left => rfl
    | right => exact unitors_mk_eq (map_id_app W _ _) ((W.obj _).as.map_id _)
  | right e =>
    cases h' with
    | left => exact (unitors_mk_eq (map_id_app W _ _) ((W.obj _).as.map_id _)).symm
    | right => rfl

/-- Choices with the same values are equal. -/
theorem ext_mk {G G' : Choices W} (h : ∀ {x y : K _⦋0⦌} (e : Edge x y) {l m : L _⦋0⦌}
    (a : Edge l m), (⟨G.map e a, G.iso e a⟩ : Cell W e a) = ⟨G'.map e a, G'.iso e a⟩) : G = G' := by
  obtain ⟨map, iso, _, _, _, _⟩ := G
  obtain ⟨map', iso', _, _, _, _⟩ := G'
  obtain rfl : @map = @map' := by
    funext x y e l m a
    exact congrArg PSigma.fst (h e a)
  obtain rfl : @iso = @iso' := by
    funext x y e l m a
    exact eq_of_heq (PSigma.mk.inj (h e a)).2
  rfl

/-- There are choices that take given values, as soon as these are unique and satisfy the conditions
on degenerate edges. -/
theorem exists_eq_of_unique
    (P : ∀ {x y : K _⦋0⦌} (e : Edge x y) {l m : L _⦋0⦌} (a : Edge l m), Cell W e a → Prop)
    (h : ∀ {x y : K _⦋0⦌} (e : Edge x y) {l m : L _⦋0⦌} (a : Edge l m) (c c' : Cell W e a),
      P e a c → P e a c' → c = c')
    (h' : ∀ {x y : K _⦋0⦌} (e : Edge x y) {l m : L _⦋0⦌} (a : Edge l m) (c c' : Cell W e a),
      P e a c → IsNormal W e a c' → c' = c) :
    ∃ G : Choices W, ∀ {x y : K _⦋0⦌} (e : Edge x y) {l m : L _⦋0⦌} (a : Edge l m) (c : Cell W e a),
      P e a c → ⟨G.map e a, G.iso e a⟩ = c := by
  have H {x y : K _⦋0⦌} (e : Edge x y) {l m : L _⦋0⦌} (a : Edge l m) : ∃ c : Cell W e a,
      (∀ c', P e a c' → c = c') ∧ ∀ c', IsNormal W e a c' → c' = c := by
    by_cases hc : ∃ c, P e a c
    · obtain ⟨c, hc⟩ := hc
      exact ⟨c, fun c' hc' => h e a c c' hc hc', fun c' hc' => h' e a c c' hc hc'⟩
    by_cases hc' : ∃ c', IsNormal W e a c'
    · obtain ⟨c, hc'⟩ := hc'
      exact ⟨c, fun c' h => absurd ⟨c', h⟩ hc, fun c' h => h.unique hc'⟩
    · exact ⟨⟨_, Iso.refl _⟩, fun c' h => absurd ⟨c', h⟩ hc, fun c' h => absurd ⟨c', h⟩ hc'⟩
  choose c hP hc using @H
  exact ⟨{
    map e _ _ a := (c e a).1
    iso e _ _ a := (c e a).2
    map_id_left x _ _ a := congrArg PSigma.fst (hc (.id x) a _ (.left x a)).symm
    map_id_right e l := congrArg PSigma.fst (hc e (.id l) _ (.right e l)).symm
    iso_id_left x _ _ a := (hom_eq_of_mk_eq (hc (.id x) a _ (.left x a))).trans (by simp)
    iso_id_right e l := (hom_eq_of_mk_eq (hc e (.id l) _ (.right e l))).trans (by simp) }, hP⟩

/-- An edge of a subcomplex. -/
def liftEdge {A : L.Subcomplex} {l m : L _⦋0⦌} (a : Edge l m) (h : a.edge ∈ A.obj (op ⦋1⦌)) :
    Edge (X := A.toSSet) ⟨l, a.src_eq ▸ A.map (SimplexCategory.δ 1).op h⟩
      ⟨m, a.tgt_eq ▸ A.map (SimplexCategory.δ 0).op h⟩ :=
  .mk (⟨a.edge, h⟩ : A.toSSet _⦋1⦌) (Subtype.ext a.src_eq) (Subtype.ext a.tgt_eq)

/-- Choices on a subcomplex of the second factor satisfy the conditions on degenerate edges. -/
theorem IsNormal.eq_comap {A : L.Subcomplex} (G : Choices (W.comap A.ι)) {x y : K _⦋0⦌}
    {e : Edge x y} {l m : L _⦋0⦌} {a : Edge l m} {c : Cell W e a} (hc : IsNormal W e a c)
    (h : a.edge ∈ A.obj (op ⦋1⦌)) : c = ⟨G.map e (liftEdge a h), G.iso e (liftEdge a h)⟩ := by
  cases hc with
  | left x =>
    exact mk_eq_mk (G.map_id_left x (liftEdge a h))
      ((G.iso_id_left x (liftEdge a h)).trans (Category.assoc _ _ _).symm)
  | right e =>
    have hl : liftEdge (.id _) h = .id _ := Edge.ext (Subtype.ext rfl)
    have hm := (congrArg (G.map e) hl).trans (G.map_id_right e _)
    refine mk_eq_mk hm ?_
    have H := G.iso_of_eq_id e hl rfl rfl (by
      rw [hl]
      exact congrArg (· ≫ _) (map_id_app (W.comap A.ι) _ _)) hm.symm
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at H
    exact H.trans (Category.assoc _ _ _).symm

/-- Choices extend from a subcomplex of the second factor. -/
theorem exists_extension {A : L.Subcomplex} (G' : Choices (W.comap A.ι)) :
    ∃ G : Choices W, G.comap A.ι = G' := by
  obtain ⟨G, hG⟩ := exists_eq_of_unique (W := W) (fun e _ _ a c => ∃ h : a.edge ∈ A.obj (op ⦋1⦌),
    c = ⟨G'.map e (liftEdge a h), G'.iso e (liftEdge a h)⟩)
    (fun _ _ _ _ _ _ ⟨_, h⟩ ⟨_, h'⟩ => h.trans h'.symm)
    fun _ _ _ _ _ _ ⟨h, h'⟩ hc => (hc.eq_comap G' h).trans h'.symm
  exact ⟨G, ext_mk fun e _ _ a => hG e (a.map A.ι) _ ⟨a.edge.2, rfl⟩⟩

end Choices

/-- A diagram on a product is a diagram of diagrams with choices: it can be found from its diagram
of diagrams and its restriction to a subcomplex. -/
theorem exists_curry_eq (W : Diagram L (Diagrams K B)) {A : L.Subcomplex}
    (Z' : Diagram (tensorObj K A.toSSet) B) (h : curry Z' = W.comap A.ι) :
    ∃ Z : Diagram (tensorObj K L) B, curry Z = W ∧
      Z.comap (MonoidalCategoryStruct.whiskerLeft K A.ι) = Z' := by
  obtain ⟨G', rfl⟩ := Choices.exists_uncurry_eq Z' h
  obtain ⟨G, rfl⟩ := G'.exists_extension
  exact ⟨G.uncurry, G.curry_uncurry, rfl⟩

end ComparisonTheorems.TCPresentation
