/-
Tests for the category of diagrams modulo planar isotopy.
-/
import Canon.Autonomous.DiagramCategory
import Canon.Lemmas.Autonomous.EmptyDiagram
import Canon.Lemmas.Autonomous.NoLoop
import Canon.Lemmas.Autonomous.Pieces
import Canon.Lemmas.Autonomous.WordDiagrams
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.PUnit
import Mathlib.Tactic.NormNum

/-!
# Tests for the category of diagrams modulo planar isotopy

`Autonomous.IsDiagramsModuloIsotopy i` says that a rigid monoidal structure on the sequences of wire
labels, with an interpretation `i` of the signature, is the category of diagrams modulo planar
isotopy.  That such a structure exists over every signature is part of the freeness theorem of
Joyal and Street, which is proved in this library and quoted here for all signatures and for the
signature with one object variable, whose diagrams are wires that may turn back.  Over two
signatures without object variables, where the diagrams have no wires, the category is built
and classified by hand.  The tests consist of

* consequences of `IsDiagramsModuloIsotopy i`: the morphisms are the classes of planar isotopy of
  the diagrams, composition and tensor product are compatible with planar isotopy, wires without
  turning points are identities and can be straightened, caps and cups are the evaluations and
  coevaluations, a wire that turns back twice can be straightened (the zig-zag identity), a box
  is determined by its label, the value of an object term is its sequence of wires, and without
  morphism
  variables a morphism joins sequences with an even number of wires together and no wire
  closes up to a loop;
* explicit diagrams that are composed, stacked, and turn back once or twice;
* the signature without variables: a rigid monoidal structure is the category of diagrams
  exactly when it has only one morphism;
* the signature with one morphism variable from the unit to the unit: the natural numbers under
  addition, counting boxes, are the category of diagrams; in every category of diagrams the
  endomorphisms of the unit object are counted by boxes, so a structure with a single
  endomorphism is not one;
* the existence of the category of diagrams over every signature, and over the signature with
  one object variable and no morphism variable; there the cap is a diagram of the evaluations of
  the duals, drawing one wire above another gives their tensor product, a wire cannot end, and
  a structure in which the wire is its own dual is not the category of diagrams;
* uniqueness: every morphism variable has a diagram with one box, every wire has a cap and a
  cup, and two rigid monoidal structures that are both the category of diagrams over the same
  signature differ by an isomorphism of categories that is the identity on objects and
  respects the tensor product, the structure maps, the interpretations of the variables and
  the duality maps of single wires;
* the duals: in a category of diagrams the only isomorphisms are the identities, so a dual of
  an object is unique together with its evaluation and its coevaluation, and the rigid
  structure is determined by the monoidal structure.
-/

namespace Autonomous.DiagramCategorySanity

open CategoryTheory MonoidalCategory

universe u

/-! ### Consequences of being the category of diagrams -/

/-- A word of cups and caps joins sequences whose lengths have the same parity: a cup adds two
strands and a cap removes two. -/
theorem even_length_add_length_of_isPath {T : WordCat.Sig.{u}} [IsEmpty T.Box]
    {X Y : List T.Label} {w : List (WordCat.Slab T)} (hw : WordCat.IsPath X w Y) :
    Even (X.length + Y.length) := by
  induction w generalizing X with
  | nil =>
    have hXY : X = Y := hw
    rw [hXY]
    exact ⟨Y.length, rfl⟩
  | cons s w ih =>
    obtain ⟨rfl, hw'⟩ : X = s.src ∧ WordCat.IsPath s.tgt w Y := hw
    have h := ih hw'
    obtain ⟨l, g, r⟩ := s
    cases g with
    | box f => exact isEmptyElim f
    | cup x =>
      simp only [WordCat.Slab.src, WordCat.Slab.tgt, WordCat.Gen.dom, WordCat.Gen.cod,
        List.length_append, List.length_cons, List.length_nil] at h ⊢
      rw [Nat.even_iff] at h ⊢
      omega
    | cap x =>
      simp only [WordCat.Slab.src, WordCat.Slab.tgt, WordCat.Gen.dom, WordCat.Gen.cod,
        List.length_append, List.length_cons, List.length_nil] at h ⊢
      rw [Nat.even_iff] at h ⊢
      omega

section Consequences

variable {S : Signature.{u}} [Category.{u} (List (S.Obj × ℤ))]
  [MonoidalCategory (List (S.Obj × ℤ))] [RigidCategory (List (S.Obj × ℤ))]
  {i : Interpretation S (List (S.Obj × ℤ))}

/-- In a category of diagrams the morphisms are the classes of planar isotopy of the diagrams:
there is a choice of a diagram `φ f` for every morphism `f : X ⟶ Y`, with domain `X` and
codomain `Y`, such that two morphisms with planar isotopic diagrams are equal, and every diagram
is planar isotopic to the diagram of a morphism from its domain to its codomain. -/
theorem morphisms_are_isotopy_classes (h : IsDiagramsModuloIsotopy i) :
    ∃ φ : ∀ X Y : List (S.Obj × ℤ), (X ⟶ Y) → Diagram S,
      (∀ X Y (f : X ⟶ Y), (φ X Y f).dom = X ∧ (φ X Y f).cod = Y) ∧
      (∀ X Y (f g : X ⟶ Y), (φ X Y f).PlanarIsotopic (φ X Y g) → f = g) ∧
      ∀ D : Diagram S, ∃ f : D.dom ⟶ D.cod, D.PlanarIsotopic (φ D.dom D.cod f) := by
  obtain ⟨-, -, -, -, -, rep, h1, h2, h3, h4, h5, -⟩ := h
  choose φ hφ using fun (X Y : List (S.Obj × ℤ)) (f : X ⟶ Y) => h3 f
  refine ⟨φ, fun X Y f => h1 f _ (hφ X Y f), fun X Y f g hfg => ?_, fun D => ?_⟩
  · exact h5 f g _ ((h4 f _ _ (hφ X Y f)).2 hfg) (hφ X Y g)
  · obtain ⟨f, hf⟩ := h2 D
    exact ⟨f, (h4 f _ _ hf).1 (hφ _ _ f)⟩

/-- In a category of diagrams, drawing one diagram after another is compatible with planar
isotopy: if `F` is `D` followed by `E`, and `F'` is `D'` followed by `E'`, where `D'` is planar
isotopic to `D` and `E'` to `E`, then `F'` is planar isotopic to `F`. -/
theorem isotopic_of_isComp (h : IsDiagramsModuloIsotopy i) {F D E F' D' E' : Diagram S}
    (hF : F.IsComp D E) (hF' : F'.IsComp D' E') (hD : D.PlanarIsotopic D')
    (hE : E.PlanarIsotopic E') : F.PlanarIsotopic F' := by
  obtain ⟨-, -, -, -, -, rep, h1, h2, h3, h4, h5, h6, -⟩ := h
  obtain ⟨f, hf⟩ := h2 D
  have hY : E.dom = D.cod := by rw [Diagram.dom, Diagram.cod, hF.2.1]
  have key : ∀ Y, E.dom = Y → ∃ g : Y ⟶ E.cod, rep g E := by
    rintro _ rfl
    exact h2 E
  obtain ⟨g, hg⟩ := key _ hY
  have hf' := (h4 f D D' hf).2 hD
  have hg' := (h4 g E E' hg).2 hE
  exact (h4 (f ≫ g) F F' (h6 f g D E F hf hg hF)).1 (h6 f g D' E' F' hf' hg' hF')

/-- In a category of diagrams, drawing one diagram above another is compatible with planar
isotopy. -/
theorem isotopic_of_isTensor (h : IsDiagramsModuloIsotopy i) {F D E F' D' E' : Diagram S}
    (hF : F.IsTensor D E) (hF' : F'.IsTensor D' E') (hD : D.PlanarIsotopic D')
    (hE : E.PlanarIsotopic E') : F.PlanarIsotopic F' := by
  obtain ⟨-, -, -, -, -, rep, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  obtain ⟨f, hf⟩ := h2 D
  obtain ⟨g, hg⟩ := h2 E
  have hf' := (h4 f D D' hf).2 hD
  have hg' := (h4 g E E' hg).2 hE
  exact (h4 (f ⊗ₘ g) F F' (h8 f g D E F hf hg hF)).1 (h8 f g D' E' F' hf' hg' hF')

/-- In a category of diagrams, a diagram without boxes and without turning points is an
identity: its codomain is its domain, and any two such diagrams with the same domain are planar
isotopic.  So a wire that does not turn back can be straightened. -/
theorem isotopic_of_straight (h : IsDiagramsModuloIsotopy i) {D E : Diagram S} (hD : D.boxes = [])
    (hD' : ∀ p, ¬ D.IsTurn p) (hE : E.boxes = []) (hE' : ∀ p, ¬ E.IsTurn p)
    (hdom : D.dom = E.dom) : D.PlanarIsotopic E ∧ D.cod = D.dom := by
  obtain ⟨-, -, -, -, -, rep, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h
  have hDr := h10 D.dom D hD hD' rfl
  have hEr := h10 D.dom E hE hE' hdom.symm
  exact ⟨(h4 _ D E hDr).1 hEr, (h1 _ D hDr).2⟩

/-- In a category of diagrams, prolonging a diagram to the right by a diagram without boxes and
without turning points does not change its class of planar isotopy. -/
theorem isotopic_of_isComp_straight_right (h : IsDiagramsModuloIsotopy i) {F D E : Diagram S}
    (hF : F.IsComp D E) (hE : E.boxes = []) (hE' : ∀ p, ¬ E.IsTurn p) :
    F.PlanarIsotopic D := by
  obtain ⟨-, -, -, -, -, rep, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h
  obtain ⟨f, hf⟩ := h2 D
  have hY : E.dom = D.cod := by rw [Diagram.dom, Diagram.cod, hF.2.1]
  have hFr := h6 f (𝟙 D.cod) D E F hf (h10 D.cod E hE hE' hY) hF
  rw [Category.comp_id] at hFr
  exact (h4 f F D hFr).1 hf

/-- In a category of diagrams, prolonging a diagram to the left by a diagram without boxes and
without turning points does not change its class of planar isotopy. -/
theorem isotopic_of_isComp_straight_left (h : IsDiagramsModuloIsotopy i) {F D E : Diagram S}
    (hF : F.IsComp D E) (hD : D.boxes = []) (hD' : ∀ p, ¬ D.IsTurn p) :
    F.PlanarIsotopic E := by
  obtain ⟨-, -, -, -, -, rep, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h
  have hDr := h10 D.dom D hD hD' rfl
  have hY : E.dom = D.dom := by rw [← (h1 _ D hDr).2, Diagram.dom, Diagram.cod, hF.2.1]
  have key : ∀ Y, E.dom = Y → ∃ g : Y ⟶ E.cod, rep g E := by
    rintro _ rfl
    exact h2 E
  obtain ⟨g, hg⟩ := key _ hY
  have hFr := h6 (𝟙 D.dom) g D E F hDr hg hF
  rw [Category.id_comp] at hFr
  exact (h4 g F E hFr).1 hg

/-- In a category of diagrams the value of an object term under the interpretation is its
sequence of wires: the wires of its variables in the order of the tensor factors, each with the
number of right duals minus the number of left duals around it, and in the opposite order under
an odd number of duals. -/
theorem eval_eq_wires (h : IsDiagramsModuloIsotopy i) (t : ObjTerm S.Obj) :
    t.eval i.obj = t.wires :=
  h.eval_eq_wires t

/-- In a category of diagrams the double right dual `A**` of an object variable is the wire
`(A, 2)`, its triple left dual `***A` is the wire `(A, -3)`, and the right dual `(A ⊗ B)*` of a
tensor product is the wire `(B, 1)` above the wire `(A, 1)`. -/
theorem eval_duals (h : IsDiagramsModuloIsotopy i) (a b : S.Obj) :
    ((i.obj a)ᘁ)ᘁ = [(a, 2)] ∧
      (ᘁ(ᘁ(ᘁ(i.obj a) : List (S.Obj × ℤ)) : List (S.Obj × ℤ)) : List (S.Obj × ℤ)) = [(a, -3)] ∧
      (i.obj a ⊗ i.obj b)ᘁ = [(b, 1), (a, 1)] :=
  ⟨h.eval_eq_wires (.rightDual (.rightDual (.var a))),
    h.eval_eq_wires (.leftDual (.leftDual (.leftDual (.var a)))),
    h.eval_eq_wires (.rightDual (.tensor (.var a) (.var b)))⟩

/-- In a category of diagrams the evaluation of a wire is a cap: two diagrams without boxes and
with at most one turning point, whose inputs are the wire `(a, n + 1)` above the wire `(a, n)`
and which have no output, are planar isotopic. -/
theorem isotopic_of_cap (h : IsDiagramsModuloIsotopy i) (a : S.Obj) (n : ℤ) {D E : Diagram S}
    (hD : D.boxes = []) (hD' : ∀ p q, D.IsTurn p → D.IsTurn q → p = q)
    (hDd : D.dom = [(a, n + 1), (a, n)]) (hDc : D.cod = [])
    (hE : E.boxes = []) (hE' : ∀ p q, E.IsTurn p → E.IsTurn q → p = q)
    (hEd : E.dom = [(a, n + 1), (a, n)]) (hEc : E.cod = []) : D.PlanarIsotopic E := by
  obtain ⟨htensor, hunit, hdual, -, -, rep, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h16⟩ := h
  have hdom : ([(a, n)] : List (S.Obj × ℤ))ᘁ ⊗ [(a, n)] = [(a, n + 1), (a, n)] := by
    rw [htensor, hdual]
    rfl
  have hDr := (h14 (a, n) D hD hD').1 (hDd.trans hdom.symm) (hDc.trans hunit.symm)
  have hEr := (h14 (a, n) E hE hE').1 (hEd.trans hdom.symm) (hEc.trans hunit.symm)
  exact (h4 _ D E hDr).1 hEr

/-- In a category of diagrams the coevaluation of a wire is a cup: two diagrams without boxes
and with at most one turning point, which have no input and whose outputs are the wire `(a, n)`
above the wire `(a, n + 1)`, are planar isotopic. -/
theorem isotopic_of_cup (h : IsDiagramsModuloIsotopy i) (a : S.Obj) (n : ℤ) {D E : Diagram S}
    (hD : D.boxes = []) (hD' : ∀ p q, D.IsTurn p → D.IsTurn q → p = q)
    (hDd : D.dom = []) (hDc : D.cod = [(a, n), (a, n + 1)])
    (hE : E.boxes = []) (hE' : ∀ p q, E.IsTurn p → E.IsTurn q → p = q)
    (hEd : E.dom = []) (hEc : E.cod = [(a, n), (a, n + 1)]) : D.PlanarIsotopic E := by
  obtain ⟨htensor, hunit, hdual, -, -, rep, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h16⟩ := h
  have hcod : [(a, n)] ⊗ ([(a, n)] : List (S.Obj × ℤ))ᘁ = [(a, n), (a, n + 1)] := by
    rw [htensor, hdual]
    rfl
  have hDr := (h14 (a, n) D hD hD').2.1 (hDd.trans hunit.symm) (hDc.trans hcod.symm)
  have hEr := (h14 (a, n) E hE hE').2.1 (hEd.trans hunit.symm) (hEc.trans hcod.symm)
  exact (h4 _ D E hDr).1 hEr

/-- In a category of diagrams a box is determined by its label up to planar isotopy: two
diagrams with a single box labelled `f`, without turning points, whose inputs and outputs are
the wires of the domain and of the codomain of `f`, are planar isotopic. -/
theorem isotopic_of_box (h : IsDiagramsModuloIsotopy i) (f : S.Mor) {D E : Diagram S}
    (hD : D.boxes.map Prod.snd = [f]) (hD' : ∀ p, ¬ D.IsTurn p)
    (hDd : D.dom = (S.dom f).wires) (hDc : D.cod = (S.cod f).wires)
    (hE : E.boxes.map Prod.snd = [f]) (hE' : ∀ p, ¬ E.IsTurn p)
    (hEd : E.dom = (S.dom f).wires) (hEc : E.cod = (S.cod f).wires) : D.PlanarIsotopic E := by
  have h15 := h.eval_eq_wires
  obtain ⟨-, -, -, -, -, rep, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h16⟩ :=
    h
  have hDr := h16 f D hD hD' (hDd.trans (h15 _).symm) (hDc.trans (h15 _).symm)
  have hEr := h16 f E hE hE' (hEd.trans (h15 _).symm) (hEc.trans (h15 _).symm)
  exact (h4 _ D E hDr).1 hEr

/-- In a category of diagrams a wire that turns back twice can be straightened: a cup drawn
above a wire, followed by a wire drawn above a cap, is planar isotopic to a straight wire.
This is the zig-zag identity of the right dual of a wire, read in diagrams. -/
theorem isotopic_of_zigzag (h : IsDiagramsModuloIsotopy i) (a : S.Obj) (n : ℤ)
    {C W Z₁ W' K Z₂ Z G : Diagram S}
    (hC : C.boxes = []) (hC' : ∀ p q, C.IsTurn p → C.IsTurn q → p = q)
    (hCd : C.dom = []) (hCc : C.cod = [(a, n), (a, n + 1)])
    (hW : W.boxes = []) (hW' : ∀ p, ¬ W.IsTurn p) (hWd : W.dom = [(a, n)])
    (hZ₁ : Z₁.IsTensor C W)
    (hV : W'.boxes = []) (hV' : ∀ p, ¬ W'.IsTurn p) (hVd : W'.dom = [(a, n)])
    (hK : K.boxes = []) (hK' : ∀ p q, K.IsTurn p → K.IsTurn q → p = q)
    (hKd : K.dom = [(a, n + 1), (a, n)]) (hKc : K.cod = [])
    (hZ₂ : Z₂.IsTensor W' K) (hZ : Z.IsComp Z₁ Z₂)
    (hG : G.boxes = []) (hG' : ∀ p, ¬ G.IsTurn p) (hGd : G.dom = [(a, n)]) :
    Z.PlanarIsotopic G := by
  obtain ⟨htensor, hunit, hright, -, -, rep, c1, -, -, c4, c5, c6, -, c8, -, c10, c11, c12, c13,
    c14, -⟩ := h
  have key : ∀ {P Q : List (S.Obj × ℤ)} (f : P ⟶ Q) (D : Diagram S), D.boxes = [] →
      (∀ p, ¬ D.IsTurn p) → rep f D → ∃ e : P = Q, f = eqToHom e := by
    intro P Q f D hb ht hf
    have h1 := c10 P D hb ht (c1 f D hf).1
    have hPQ : P = Q := (c1 _ D h1).2.symm.trans (c1 f D hf).2
    subst hPQ
    exact ⟨rfl, c5 f (𝟙 P) D hf h1⟩
  have transport : ∀ {P Q Q' : List (S.Obj × ℤ)} (f : P ⟶ Q) (e : Q = Q') (D : Diagram S),
      rep f D → rep (f ≫ eqToHom e) D := by
    intro P Q Q' f e D hf
    subst e
    simpa using hf
  have hY : ([(a, n)] : List (S.Obj × ℤ))ᘁ = [(a, n + 1)] := by
    rw [hright]
    rfl
  have rη : rep (η_ ([(a, n)] : List (S.Obj × ℤ)) ([(a, n)] : List (S.Obj × ℤ))ᘁ) C :=
    (c14 (a, n) C hC hC').2.1 (by rw [hCd, hunit]) (by rw [hCc, htensor, hY]; rfl)
  have rε : rep (ε_ ([(a, n)] : List (S.Obj × ℤ)) ([(a, n)] : List (S.Obj × ℤ))ᘁ) K :=
    (c14 (a, n) K hK hK').1 (by rw [hKd, htensor, hY]; rfl) (by rw [hKc, hunit])
  have r1 := c8 _ _ C W Z₁ rη (c10 _ W hW hW' hWd) hZ₁
  have r2 := c8 _ _ W' K Z₂ (c10 _ W' hV hV' hVd) rε hZ₂
  have hok : Diagram.StripOK 0 1 ([(a, n), (a, n + 1), (a, n)] : List (S.Obj × ℤ)).length
      (Diagram.canon 0) (Diagram.canon 0) :=
    ⟨zero_lt_one, Diagram.canon_decr 0 _, Diagram.canon_decr 0 _⟩
  obtain ⟨eα, hα⟩ := key (α_ ([(a, n)] : List (S.Obj × ℤ)) ([(a, n)] : List (S.Obj × ℤ))ᘁ
      [(a, n)]).hom _ Diagram.strip_boxes (Diagram.strip_not_isTurn hok)
    (c11 _ _ _ _ Diagram.strip_boxes (Diagram.strip_not_isTurn hok) (by
      rw [Diagram.dom, Diagram.strip_ins hok, Diagram.hts_map_snd, htensor, htensor, hY]
      rfl))
  have r1' := transport _ eα Z₁ r1
  rw [← hα] at r1'
  have r := c6 _ _ Z₁ Z₂ Z r1' r2 hZ
  have hz : ((η_ ([(a, n)] : List (S.Obj × ℤ)) ([(a, n)] : List (S.Obj × ℤ))ᘁ ⊗ₘ
      𝟙 ([(a, n)] : List (S.Obj × ℤ))) ≫ (α_ ([(a, n)] : List (S.Obj × ℤ))
      ([(a, n)] : List (S.Obj × ℤ))ᘁ [(a, n)]).hom) ≫ (𝟙 ([(a, n)] : List (S.Obj × ℤ)) ⊗ₘ
      ε_ ([(a, n)] : List (S.Obj × ℤ)) ([(a, n)] : List (S.Obj × ℤ))ᘁ) =
      (λ_ ([(a, n)] : List (S.Obj × ℤ))).hom ≫ (ρ_ ([(a, n)] : List (S.Obj × ℤ))).inv := by
    rw [Category.assoc, tensorHom_id, id_tensorHom]
    exact ExactPairing.evaluation_coevaluation _ _
  rw [hz] at r
  have rl : rep (λ_ ([(a, n)] : List (S.Obj × ℤ))).hom G :=
    c12 _ G hG hG' (by rw [hGd, htensor, hunit]; rfl)
  have rr : rep (ρ_ ([(a, n)] : List (S.Obj × ℤ))).hom G :=
    c13 _ G hG hG' (by rw [hGd, htensor, hunit]; rfl)
  obtain ⟨eρ, hρ⟩ := key _ G hG hG' rr
  have hinv : (ρ_ ([(a, n)] : List (S.Obj × ℤ))).inv = eqToHom eρ.symm := by
    rw [← cancel_mono (ρ_ ([(a, n)] : List (S.Obj × ℤ))).hom, Iso.inv_hom_id, hρ]
    simp
  have rG := transport _ eρ.symm G rl
  rw [← hinv] at rG
  exact (c4 _ Z G r).1 rG

/-- In a category of diagrams over a signature without morphism variables every wire has two
ends: there is a morphism from `X` to `Y` only if `X` and `Y` have an even number of wires
together. -/
theorem even_length_add_length_of_hom [IsEmpty S.Mor] (h : IsDiagramsModuloIsotopy i)
    {X Y : List (S.Obj × ℤ)} (f : X ⟶ Y) : Even (X.length + Y.length) := by
  obtain ⟨-, -, -, -, -, rep, c1, -, c3, -⟩ := h
  obtain ⟨D, hD⟩ := c3 f
  obtain ⟨rfl, rfl⟩ := c1 f D hD
  have : IsEmpty S.wordSig.Box := ‹IsEmpty S.Mor›
  exact even_length_add_length_of_isPath (T := S.wordSig) D.isPath_sweep

/-- In a category of diagrams over a signature without morphism variables the unit object has
no endomorphism but the identity: a wire does not close up to a loop.  Along a loop the winding
number would go up or down by `2`. -/
theorem eq_id_of_end_unit [IsEmpty S.Mor] (h : IsDiagramsModuloIsotopy i)
    (f : 𝟙_ (List (S.Obj × ℤ)) ⟶ 𝟙_ (List (S.Obj × ℤ))) : f = 𝟙 _ := by
  obtain ⟨-, hunit, -, -, -, rep, c1, -, c3, c4, c5, -⟩ := h
  have : IsEmpty S.wordSig.Box := ‹IsEmpty S.Mor›
  have hd : ∀ y : S.wordSig.Label, S.wordSig.dual (S.wordSig.dual y) ≠ y := by
    intro y hy
    have h2 : y.2 + 1 + 1 = y.2 := congrArg Prod.snd hy
    omega
  have key : ∀ (g : 𝟙_ (List (S.Obj × ℤ)) ⟶ 𝟙_ (List (S.Obj × ℤ))) (D : Diagram S), rep g D →
      D.PlanarIsotopic (Diagram.std [] []) := by
    intro g D hD
    obtain ⟨h1, h2⟩ := c1 g D hD
    rw [hunit] at h1 h2
    obtain ⟨w, hw, hiso⟩ := D.exists_planarIsotopic_std
    rw [h1, h2] at hw
    rw [h1, WordCat.IsPath.eq_nil_of_nil_nil hd hw] at hiso
    exact hiso
  obtain ⟨D, hD⟩ := c3 f
  obtain ⟨D', hD'⟩ := c3 (𝟙 (𝟙_ (List (S.Obj × ℤ))))
  exact c5 f (𝟙 _) D' ((c4 f D D' hD).2 ((key f D hD).trans (key _ D' hD').symm)) hD'

end Consequences

/-! ### Explicit diagrams -/

/-- A diagram all of whose edges carry the same winding number has no turning point. -/
theorem not_isTurn_of_num_eq {S : Signature.{u}} {D : Diagram S} {n : ℤ}
    (h : ∀ e ∈ D.edges, e.num = n) (p : ℝ × ℝ) : ¬ D.IsTurn p := by
  rintro ⟨-, e, he, e', he', -, -, hne⟩
  exact hne ((h e he).trans (h e' he').symm)

section Examples

variable (S : Signature.{u})

/-- The wire from `(0, 0)` to `(1, 1)` followed by the wire from `(1, 1)` to `(2, 3)` is the wire
from `(0, 0)` to `(2, 3)` with a vertex at `(1, 1)`; the second wire is not followed by the
first.  In a category of diagrams the long wire is planar isotopic to its first half. -/
theorem isComp_wire_wire (a : S.Obj) :
    ∃ F D E : Diagram S,
      D.edges = [((0, 0), (1, 1), a, 0)] ∧ E.edges = [((1, 1), (2, 3), a, 0)] ∧
      F.edges = [((0, 0), (1, 1), a, 0), ((1, 1), (2, 3), a, 0)] ∧
      F.IsComp D E ∧ ¬ F.IsComp E D ∧
      ∀ [Category.{u} (List (S.Obj × ℤ))] [MonoidalCategory (List (S.Obj × ℤ))]
        [RigidCategory (List (S.Obj × ℤ))] (i : Interpretation S (List (S.Obj × ℤ))),
        IsDiagramsModuloIsotopy i → F.PlanarIsotopic D := by
  have h0 : Even ((a, (0 : ℤ)) : S.Obj × ℤ).2 := ⟨0, rfl⟩
  have hF : Diagram.NodeOK S 0 2 (1, 1) [((a, 0), 0)] [((a, 0), 3)] [] :=
    ⟨by norm_num, by norm_num, by simp, by simp,
      Or.inr (Or.inr (Or.inr ⟨rfl, (a, 0), 0, 3, rfl, rfl⟩))⟩
  have hFe : (Diagram.nodeD 0 2 (1, 1) [((a, 0), 0)] [((a, 0), 3)] [] hF).edges =
      [((0, 0), (1, 1), a, 0), ((1, 1), (2, 3), a, 0)] := by
    show [mkEdge (a, 0) (0, 0) (1, 1), mkEdge (a, 0) (1, 1) (2, 3)] = _
    rw [mkEdge_of_even (a, 0) (0, 0) (1, 1) h0, mkEdge_of_even (a, 0) (1, 1) (2, 3) h0]
  have hDe : (Diagram.wireD 0 1 (a, 0) 0 1 zero_lt_one : Diagram S).edges =
      [((0, 0), (1, 1), a, 0)] := by
    show [mkEdge (a, 0) (0, 0) (1, 1)] = _
    rw [mkEdge_of_even (a, 0) (0, 0) (1, 1) h0]
  have hEe : (Diagram.wireD 1 2 (a, 0) 1 3 one_lt_two : Diagram S).edges =
      [((1, 1), (2, 3), a, 0)] := by
    show [mkEdge (a, 0) (1, 1) (2, 3)] = _
    rw [mkEdge_of_even (a, 0) (1, 1) (2, 3) h0]
  refine ⟨Diagram.nodeD 0 2 (1, 1) [((a, 0), 0)] [((a, 0), 3)] [] hF,
    Diagram.wireD 0 1 (a, 0) 0 1 zero_lt_one, Diagram.wireD 1 2 (a, 0) 1 3 one_lt_two,
    hDe, hEe, hFe, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun b => ?_, fun e => ?_⟩, fun h => ?_,
    fun i hi => ?_⟩
  · show b ∈ ([] : List ((ℝ × ℝ) × S.Mor)) ↔
      b ∈ ([] : List ((ℝ × ℝ) × S.Mor)) ∨
      b ∈ ([] : List ((ℝ × ℝ) × S.Mor))
    simp
  · rw [hFe, hDe, hEe]
    simp
  · have h1 : (2 : ℝ) = 0 := h.1
    norm_num at h1
  · refine (isotopic_of_straight
      (D := Diagram.nodeD 0 2 (1, 1) [((a, 0), 0)] [((a, 0), 3)] [] hF)
      (E := Diagram.wireD 0 1 (a, 0) 0 1 zero_lt_one) hi rfl
      (not_isTurn_of_num_eq (n := 0) ?_) rfl (not_isTurn_of_num_eq (n := 0) ?_) rfl).1
    · intro e he
      rw [hFe] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rfl
    · intro e he
      rw [hDe] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      rfl

/-- The cap on the wire `(a, 0)`: the wire enters at the height `0`, turns back at the point
`(1/2, 1/2)` and leaves at the height `1` with the winding number `1`.  It has exactly one
turning point, and in a category of diagrams it is planar isotopic to every diagram without
boxes and with at most one turning point that has the same inputs and no output. -/
theorem isTurn_cap (a : S.Obj) :
    ∃ D : Diagram S,
      D.edges = [((1 / 2, 1 / 2), (0, 1), a, 1), ((0, 0), (1 / 2, 1 / 2), a, 0)] ∧
      D.boxes = [] ∧ D.dom = [(a, 1), (a, 0)] ∧ D.cod = [] ∧
      D.IsTurn (1 / 2, 1 / 2) ∧ (∀ p, D.IsTurn p → p = (1 / 2, 1 / 2)) ∧
      ∀ [Category.{u} (List (S.Obj × ℤ))] [MonoidalCategory (List (S.Obj × ℤ))]
        [RigidCategory (List (S.Obj × ℤ))] (i : Interpretation S (List (S.Obj × ℤ))),
        IsDiagramsModuloIsotopy i → ∀ G : Diagram S, G.boxes = [] →
          (∀ p q, G.IsTurn p → G.IsTurn q → p = q) → G.dom = [(a, 1), (a, 0)] →
          G.cod = [] →
          D.PlanarIsotopic G := by
  have h0 : Even ((a, (0 : ℤ)) : S.Obj × ℤ).2 := ⟨0, rfl⟩
  have h1 : ¬ Even ((a, (1 : ℤ)) : S.Obj × ℤ).2 := Int.not_even_one
  have hC : Diagram.NodeOK S 0 1 (1 / 2, 1 / 2) [((a, 1), 1), ((a, 0), 0)] [] [] :=
    ⟨by norm_num, by norm_num, by simp, by simp,
      Or.inr (Or.inl ⟨rfl, (a, 0), 1, 0, rfl, rfl⟩)⟩
  have hCe : (Diagram.nodeD 0 1 (1 / 2, 1 / 2) [((a, 1), 1), ((a, 0), 0)] [] [] hC).edges =
      [((1 / 2, 1 / 2), (0, 1), a, 1), ((0, 0), (1 / 2, 1 / 2), a, 0)] := by
    show [mkEdge (a, 1) (0, 1) (1 / 2, 1 / 2), mkEdge (a, 0) (0, 0) (1 / 2, 1 / 2)] = _
    rw [mkEdge_of_not_even (a, 1) (0, 1) (1 / 2, 1 / 2) h1,
      mkEdge_of_even (a, 0) (0, 0) (1 / 2, 1 / 2) h0]
  have hturn : ∀ p,
      (Diagram.nodeD 0 1 (1 / 2, 1 / 2) [((a, 1), 1), ((a, 0), 0)] [] [] hC).IsTurn p →
      p = (1 / 2, 1 / 2) := by
    rintro p ⟨-, e, he, e', he', h2, h3, -⟩
    rw [hCe] at he he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact h3.symm
    · rw [← h2] at h3
      norm_num [Edge.src, Edge.tgt] at h3
    · exact h2.symm
    · exact h2.symm
  refine ⟨Diagram.nodeD 0 1 (1 / 2, 1 / 2) [((a, 1), 1), ((a, 0), 0)] [] [] hC, hCe, rfl, rfl,
    rfl, ⟨by simp [Diagram.nodeD], ((0, 0), (1 / 2, 1 / 2), a, 0), ?_,
      ((1 / 2, 1 / 2), (0, 1), a, 1), ?_, rfl, rfl, (zero_ne_one : (0 : ℤ) ≠ 1)⟩, hturn,
    fun i hi G hG hG' hGd hGc => ?_⟩
  · rw [hCe]
    simp
  · rw [hCe]
    simp
  · exact isotopic_of_cap hi a 0 rfl (fun p q hp hq => (hturn p hp).trans (hturn q hq).symm) rfl
      rfl hG hG' hGd hGc

/-- Two parallel straight wires between the sides `x = 0` and `x = 1`: the wire `(a, 0)` at the
height `3` and the wire `(b, 0)` at the height `0`. -/
def twoWires (a b : S.Obj) : Diagram S where
  left := 0
  right := 1
  bottom := -1
  top := 4
  edges := [((0, 3), (1, 3), a, 0), ((0, 0), (1, 0), b, 0)]
  boxes := []
  ins := [(3, a, 0), (0, b, 0)]
  outs := [(3, a, 0), (0, b, 0)]
  left_lt_right := by norm_num
  bottom_lt_top := by norm_num
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [Edge.src, Edge.tgt]
  edge_runs := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> norm_num [Edge.src, Edge.tgt, Edge.num, Runs, Forward]
  edge_mem := by
    intro e he p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rcases hp with rfl | rfl <;> norm_num [Edge.src, Edge.tgt]
  box_mem := by simp
  planar := by
    intro e he e' he' hne p hp hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact absurd rfl hne
    · exact segments_meet_only_at_ends (by norm_num [orient, dotp, Edge.src, Edge.tgt]) hp hp'
    · exact segments_meet_only_at_ends (by norm_num [orient, dotp, Edge.src, Edge.tgt]) hp hp'
    · exact absurd rfl hne
  box_planar := by simp
  joint_tgt := by
    intro e he h1 h2 _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> norm_num [Edge.tgt] at h2
  joint_src := by
    intro e he h1 h2 _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> norm_num [Edge.src] at h1
  tgt_inj := by
    intro e he e' he' h _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · rfl
    · norm_num [Edge.tgt] at h
    · norm_num [Edge.tgt] at h
    · rfl
  src_inj := by
    intro e he e' he' h _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · rfl
    · norm_num [Edge.src] at h
    · norm_num [Edge.src] at h
    · rfl
  joint_mem := by
    intro e he e' he' h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      norm_num [Edge.src, Edge.tgt] at h
  ins_sorted := by norm_num
  outs_sorted := by norm_num
  ins_edge := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨((0, 3), (1, 3), a, 0), by simp, Or.inl rfl, rfl⟩
    · exact ⟨((0, 0), (1, 0), b, 0), by simp, Or.inl rfl, rfl⟩
  outs_edge := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨((0, 3), (1, 3), a, 0), by simp, Or.inr rfl, rfl⟩
    · exact ⟨((0, 0), (1, 0), b, 0), by simp, Or.inr rfl, rfl⟩
  edge_ins := by
    intro e he p hp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rcases hp with rfl | rfl
    · simp [Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    · norm_num [Edge.tgt] at h
    · simp [Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    · norm_num [Edge.tgt] at h
  edge_outs := by
    intro e he p hp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rcases hp with rfl | rfl
    · norm_num [Edge.src] at h
    · simp [Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    · norm_num [Edge.src] at h
    · simp [Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

/-- The straight wire `(a, 0)` at the height `3`, in a rectangle between the heights `2` and
`4`, drawn above the straight wire `(b, 0)` at the height `0`, in a rectangle between the heights
`-1` and `1`, gives the diagram of the two parallel wires; the second wire is not drawn above
the first.  In a category of diagrams the two parallel wires are planar isotopic to every
diagram without boxes and without turning points that has the inputs `(a, 0)`, `(b, 0)`. -/
theorem isTensor_wire_wire (a b : S.Obj) :
    ∃ F D E : Diagram S,
      D.edges = [((0, 3), (1, 3), a, 0)] ∧ D.bottom = 2 ∧ D.top = 4 ∧
      E.edges = [((0, 0), (1, 0), b, 0)] ∧ E.bottom = -1 ∧ E.top = 1 ∧
      F.edges = [((0, 3), (1, 3), a, 0), ((0, 0), (1, 0), b, 0)] ∧
      F.IsTensor D E ∧ ¬ F.IsTensor E D ∧
      ∀ [Category.{u} (List (S.Obj × ℤ))] [MonoidalCategory (List (S.Obj × ℤ))]
        [RigidCategory (List (S.Obj × ℤ))] (i : Interpretation S (List (S.Obj × ℤ))),
        IsDiagramsModuloIsotopy i → ∀ G : Diagram S, G.boxes = [] → (∀ p, ¬ G.IsTurn p) →
          G.dom = [(a, 0), (b, 0)] → F.PlanarIsotopic G := by
  have ha : Even ((a, (0 : ℤ)) : S.Obj × ℤ).2 := ⟨0, rfl⟩
  have hb : Even ((b, (0 : ℤ)) : S.Obj × ℤ).2 := ⟨0, rfl⟩
  have hDe : (Diagram.wireD 0 1 (a, 0) 3 3 zero_lt_one : Diagram S).edges =
      [((0, 3), (1, 3), a, 0)] := by
    show [mkEdge (a, 0) (0, 3) (1, 3)] = _
    rw [mkEdge_of_even (a, 0) (0, 3) (1, 3) ha]
  have hEe : (Diagram.wireD 0 1 (b, 0) 0 0 zero_lt_one : Diagram S).edges =
      [((0, 0), (1, 0), b, 0)] := by
    show [mkEdge (b, 0) (0, 0) (1, 0)] = _
    rw [mkEdge_of_even (b, 0) (0, 0) (1, 0) hb]
  refine ⟨twoWires S a b, Diagram.wireD 0 1 (a, 0) 3 3 zero_lt_one,
    Diagram.wireD 0 1 (b, 0) 0 0 zero_lt_one, hDe, ?_, ?_, hEe, ?_, ?_, rfl,
    ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, fun x => ?_, fun e => ?_⟩, fun h => ?_,
    fun i hi G hG hG' hGd => ?_⟩
  · show min (3 : ℝ) 3 - 1 = 2
    norm_num
  · show max (3 : ℝ) 3 + 1 = 4
    norm_num
  · show min (0 : ℝ) 0 - 1 = -1
    norm_num
  · show max (0 : ℝ) 0 + 1 = 1
    norm_num
  · show max (0 : ℝ) 0 + 1 ≤ min (3 : ℝ) 3 - 1
    norm_num
  · show x ∈ ([] : List ((ℝ × ℝ) × S.Mor)) ↔
      x ∈ ([] : List ((ℝ × ℝ) × S.Mor)) ∨
      x ∈ ([] : List ((ℝ × ℝ) × S.Mor))
    simp
  · rw [hDe, hEe]
    show e ∈ [((0, 3), (1, 3), a, 0), ((0, 0), (1, 0), b, 0)] ↔ _
    simp
  · have h1 : max (3 : ℝ) 3 + 1 ≤ min (0 : ℝ) 0 - 1 := h.2.2.1
    norm_num at h1
  · refine (isotopic_of_straight (D := twoWires S a b) (E := G) hi rfl
      (not_isTurn_of_num_eq (n := 0) ?_) hG hG' hGd.symm).1
    intro e he
    have he' : e ∈ [((0, 3), (1, 3), a, 0), ((0, 0), (1, 0), b, 0)] := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl <;> rfl

/-- The zig-zag: the wire `(a, 0)` enters at the height `1`, runs to the right up to the point
`(3/2, 3)`, turns back there, runs to the left up to the point `(1/2, 6)` with the winding
number `1`, turns back again and leaves at the height `7`.  The line `x = 1` cuts it into a cup
above a wire, followed by a wire above a cap.  In a category of diagrams it is planar isotopic
to the straight wire. -/
theorem isotopic_zigzag_wire (a : S.Obj) :
    ∃ Z G : Diagram S,
      Z.edges = [((1 / 2, 6), (1, 7), a, 0), ((1, 5), (1 / 2, 6), a, 1), ((0, 1), (1, 1), a, 0),
        ((1, 7), (2, 7), a, 0), ((3 / 2, 3), (1, 5), a, 1), ((1, 1), (3 / 2, 3), a, 0)] ∧
      Z.boxes = [] ∧ Z.IsTurn (1 / 2, 6) ∧ Z.IsTurn (3 / 2, 3) ∧
      G.edges = [((0, 0), (1, 0), a, 0)] ∧
      ∀ [Category.{u} (List (S.Obj × ℤ))] [MonoidalCategory (List (S.Obj × ℤ))]
        [RigidCategory (List (S.Obj × ℤ))] (i : Interpretation S (List (S.Obj × ℤ))),
        IsDiagramsModuloIsotopy i → Z.PlanarIsotopic G := by
  have h0 : Even ((a, (0 : ℤ)) : S.Obj × ℤ).2 := ⟨0, rfl⟩
  have h1 : ¬ Even ((a, (1 : ℤ)) : S.Obj × ℤ).2 := Int.not_even_one
  have hC : Diagram.NodeOK S 0 1 (1 / 2, 6) [] [((a, 0), 7), ((a, 1), 5)] [] :=
    ⟨by norm_num, by norm_num, by simp, by norm_num,
      Or.inr (Or.inr (Or.inl ⟨rfl, (a, 0), 7, 5, rfl, rfl⟩))⟩
  have hK : Diagram.NodeOK S 1 2 (3 / 2, 3) [((a, 1), 5), ((a, 0), 1)] [] [] :=
    ⟨by norm_num, by norm_num, by norm_num, by simp,
      Or.inr (Or.inl ⟨rfl, (a, 0), 5, 1, rfl, rfl⟩)⟩
  let C : Diagram S := Diagram.nodeD 0 1 (1 / 2, 6) [] [((a, 0), 7), ((a, 1), 5)] [] hC
  let K : Diagram S := Diagram.nodeD 1 2 (3 / 2, 3) [((a, 1), 5), ((a, 0), 1)] [] [] hK
  let W : Diagram S := Diagram.wireD 0 1 (a, 0) 1 1 zero_lt_one
  let V : Diagram S := Diagram.wireD 1 2 (a, 0) 7 7 one_lt_two
  let G : Diagram S := Diagram.wireD 0 1 (a, 0) 0 0 zero_lt_one
  have hCe : C.edges = [((1 / 2, 6), (1, 7), a, 0), ((1, 5), (1 / 2, 6), a, 1)] := by
    show [mkEdge (a, 0) (1 / 2, 6) (1, 7), mkEdge (a, 1) (1 / 2, 6) (1, 5)] = _
    rw [mkEdge_of_even (a, 0) (1 / 2, 6) (1, 7) h0,
      mkEdge_of_not_even (a, 1) (1 / 2, 6) (1, 5) h1]
  have hKe : K.edges = [((3 / 2, 3), (1, 5), a, 1), ((1, 1), (3 / 2, 3), a, 0)] := by
    show [mkEdge (a, 1) (1, 5) (3 / 2, 3), mkEdge (a, 0) (1, 1) (3 / 2, 3)] = _
    rw [mkEdge_of_not_even (a, 1) (1, 5) (3 / 2, 3) h1,
      mkEdge_of_even (a, 0) (1, 1) (3 / 2, 3) h0]
  have hWe : W.edges = [((0, 1), (1, 1), a, 0)] := by
    show [mkEdge (a, 0) (0, 1) (1, 1)] = _
    rw [mkEdge_of_even (a, 0) (0, 1) (1, 1) h0]
  have hVe : V.edges = [((1, 7), (2, 7), a, 0)] := by
    show [mkEdge (a, 0) (1, 7) (2, 7)] = _
    rw [mkEdge_of_even (a, 0) (1, 7) (2, 7) h0]
  have hGe : G.edges = [((0, 0), (1, 0), a, 0)] := by
    show [mkEdge (a, 0) (0, 0) (1, 0)] = _
    rw [mkEdge_of_even (a, 0) (0, 0) (1, 0) h0]
  have hCturn : ∀ p q, C.IsTurn p → C.IsTurn q → p = q := by
    have key : ∀ p, C.IsTurn p → p = (1 / 2, 6) := by
      rintro p ⟨-, e, he, e', he', h2, h3, -⟩
      rw [hCe] at he he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl
      · exact h3.symm
      · rw [← h2] at h3
        norm_num [Edge.src, Edge.tgt] at h3
      · exact h2.symm
      · exact h2.symm
    exact fun p q hp hq => (key p hp).trans (key q hq).symm
  have hKturn : ∀ p q, K.IsTurn p → K.IsTurn q → p = q := by
    have key : ∀ p, K.IsTurn p → p = (3 / 2, 3) := by
      rintro p ⟨-, e, he, e', he', h2, h3, -⟩
      rw [hKe] at he he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl
      · exact h3.symm
      · rw [← h2] at h3
        norm_num [Edge.src, Edge.tgt] at h3
      · exact h2.symm
      · exact h2.symm
    exact fun p q hp hq => (key p hp).trans (key q hq).symm
  have hstraight : ∀ D : Diagram S, ∀ es : List (Edge S.Obj), D.edges = es →
      (∀ e ∈ es, e.num = 0) → ∀ p, ¬ D.IsTurn p := fun D es hes h =>
    not_isTurn_of_num_eq (n := 0) (by rw [hes]; exact h)
  have hWturn : ∀ p, ¬ W.IsTurn p := hstraight W _ hWe (by simp [Edge.num])
  have hVturn : ∀ p, ¬ V.IsTurn p := hstraight V _ hVe (by simp [Edge.num])
  have hGturn : ∀ p, ¬ G.IsTurn p := hstraight G _ hGe (by simp [Edge.num])
  have hWC : W.top ≤ C.bottom := by
    show max (1 : ℝ) 1 + 1 ≤ min 7 (min 5 6) - 1
    norm_num
  have hKV : K.top ≤ V.bottom := by
    show max (5 : ℝ) (max 1 3) + 1 ≤ min 7 7 - 1
    norm_num
  let Z₁ : Diagram S := C.vcomp W rfl rfl ⟨0, W.top, Diagram.separated_of_top_le C W hWC⟩
  let Z₂ : Diagram S := V.vcomp K rfl rfl ⟨0, K.top, Diagram.separated_of_top_le V K hKV⟩
  have hZ₁ : Z₁.IsTensor C W := Diagram.vcomp_isTensor C W rfl rfl hWC
  have hZ₂ : Z₂.IsTensor V K := Diagram.vcomp_isTensor V K rfl rfl hKV
  let Z : Diagram S := Z₁.hcomp Z₂ rfl rfl
  have hZ : Z.IsComp Z₁ Z₂ := Diagram.hcomp_isComp Z₁ Z₂ rfl rfl
  have hZe : Z.edges = [((1 / 2, 6), (1, 7), a, 0), ((1, 5), (1 / 2, 6), a, 1),
      ((0, 1), (1, 1), a, 0), ((1, 7), (2, 7), a, 0), ((3 / 2, 3), (1, 5), a, 1),
      ((1, 1), (3 / 2, 3), a, 0)] := by
    show (C.edges ++ W.edges) ++ (V.edges ++ K.edges) = _
    rw [hCe, hWe, hVe, hKe]
    rfl
  have hZb : ∀ p : ℝ × ℝ, p ∉ Z.boxes.map Prod.fst := fun p hp => by
    have hp' : p ∈ ([] : List (ℝ × ℝ)) := hp
    simp at hp'
  refine ⟨Z, G, hZe, rfl, ⟨hZb _, ((1, 5), (1 / 2, 6), a, 1), ?_, ((1 / 2, 6), (1, 7), a, 0), ?_,
      rfl, rfl, (one_ne_zero : (1 : ℤ) ≠ 0)⟩,
    ⟨hZb _, ((1, 1), (3 / 2, 3), a, 0), ?_, ((3 / 2, 3), (1, 5), a, 1), ?_, rfl, rfl,
      (zero_ne_one : (0 : ℤ) ≠ 1)⟩, hGe, fun i hi => ?_⟩
  · rw [hZe]
    simp
  · rw [hZe]
    simp
  · rw [hZe]
    simp
  · rw [hZe]
    simp
  · exact isotopic_of_zigzag hi a 0 (C := C) (W := W) (Z₁ := Z₁) (W' := V) (K := K) (Z₂ := Z₂)
      rfl hCturn rfl rfl rfl hWturn rfl hZ₁ rfl hVturn rfl rfl hKturn rfl rfl hZ₂ hZ rfl
      hGturn rfl

end Examples

/-! ### Signatures without object variables -/

section Scalar

/-- The category whose objects are the sequences over `α` and whose morphisms between any two
objects are the elements of the commutative monoid `M`, composed by multiplication. -/
abbrev scalarCategory (M : Type u) [CommMonoid M] (α : Type u) : Category.{u} (List α) where
  Hom _ _ := M
  id _ := 1
  comp f g := f * g
  id_comp f := one_mul f
  comp_id f := mul_one f
  assoc f g h := mul_assoc f g h

/-- The monoidal structure on `scalarCategory M α`: the tensor product of objects is
concatenation, that of morphisms is multiplication in `M`, and the associator and the unitors
are the unit of `M`. -/
abbrev scalarMonoidal (M : Type u) [CommMonoid M] (α : Type u) :
    @MonoidalCategory (List α) (scalarCategory M α) :=
  letI := scalarCategory M α
  { tensorObj := fun X Y => X ++ Y
    whiskerLeft := fun _ _ _ f => f
    whiskerRight := fun f _ => f
    tensorHom := fun f g => ((f : M) * (g : M) : M)
    tensorUnit := []
    associator := fun _ _ _ => ⟨(1 : M), (1 : M), mul_one (1 : M), mul_one (1 : M)⟩
    leftUnitor := fun _ => ⟨(1 : M), (1 : M), mul_one (1 : M), mul_one (1 : M)⟩
    rightUnitor := fun _ => ⟨(1 : M), (1 : M), mul_one (1 : M), mul_one (1 : M)⟩
    tensorHom_def := fun _ _ => rfl
    id_tensorHom_id := fun _ _ => mul_one (1 : M)
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
      mul_mul_mul_comm (f₁ : M) f₂ g₁ g₂
    whiskerLeft_id := fun _ _ => rfl
    id_whiskerRight := fun _ _ => rfl
    associator_naturality := fun f₁ f₂ f₃ => by
      change (f₁ : M) * f₂ * f₃ * (1 : M) = 1 * (f₁ * (f₂ * f₃))
      rw [mul_one, one_mul, mul_assoc]
    leftUnitor_naturality := fun f => by
      change (f : M) * 1 = 1 * f
      rw [mul_one, one_mul]
    rightUnitor_naturality := fun f => by
      change (f : M) * 1 = 1 * f
      rw [mul_one, one_mul]
    pentagon := fun _ _ _ _ => by
      change (1 : M) * (1 * 1) = 1 * 1
      rw [mul_one, mul_one]
    triangle := fun _ _ => by
      change (1 : M) * 1 = 1
      rw [mul_one] }

/-- The rigid structure on `scalarCategory M α`: the two duals of a sequence are its reverse,
and all evaluations and coevaluations are the unit of `M`. -/
abbrev scalarRigid (M : Type u) [CommMonoid M] (α : Type u) :
    @RigidCategory (List α) (scalarCategory M α) (scalarMonoidal M α) :=
  letI := scalarCategory M α
  letI := scalarMonoidal M α
  { rightDual := fun X =>
      { rightDual := X.reverse
        exact :=
          { coevaluation' := (1 : M)
            evaluation' := (1 : M)
            coevaluation_evaluation' := by
              change (1 : M) * (1 * 1) = 1 * 1
              rw [mul_one, mul_one]
            evaluation_coevaluation' := by
              change (1 : M) * (1 * 1) = 1 * 1
              rw [mul_one, mul_one] } }
    leftDual := fun X =>
      { leftDual := X.reverse
        exact :=
          { coevaluation' := (1 : M)
            evaluation' := (1 : M)
            coevaluation_evaluation' := by
              change (1 : M) * (1 * 1) = 1 * 1
              rw [mul_one, mul_one]
            evaluation_coevaluation' := by
              change (1 : M) * (1 * 1) = 1 * 1
              rw [mul_one, mul_one] } } }

/-- The signature without object variables and with one morphism variable, from the unit to
the unit: its diagrams consist of boxes without wires. -/
def scalarSignature : Signature.{0} := ⟨PEmpty, PUnit, fun _ => .unit, fun _ => .unit⟩

/-- The signature without object variables and without morphism variables: its diagrams are
empty. -/
def emptySignature : Signature.{0} := ⟨PEmpty, PEmpty, fun f => f.elim, fun f => f.elim⟩

/-! #### The signature without variables -/

/-- Over the signature without any variable all diagrams are empty and planar isotopic to each
other, so a rigid monoidal structure on the sequences of wire labels is the category of diagrams
exactly when the unit object has only one endomorphism. -/
theorem isDiagramsModuloIsotopy_emptySignature_iff
    [Category.{0} (List (emptySignature.Obj × ℤ))]
    [MonoidalCategory (List (emptySignature.Obj × ℤ))]
    [RigidCategory (List (emptySignature.Obj × ℤ))]
    (i : Interpretation emptySignature (List (emptySignature.Obj × ℤ))) :
    IsDiagramsModuloIsotopy i ↔
      ∀ f g : 𝟙_ (List (emptySignature.Obj × ℤ)) ⟶
          𝟙_ (List (emptySignature.Obj × ℤ)),
        f = g := by
  have hnil : ∀ l : List (emptySignature.Obj × ℤ), l = [] := by
    intro l
    cases l with
    | nil => rfl
    | cons x _ => exact x.1.elim
  have hobj : ∀ X Y : List (emptySignature.Obj × ℤ), X = Y := fun X Y =>
    (hnil X).trans (hnil Y).symm
  have hedges : ∀ l : List (Edge emptySignature.Obj), l = [] := by
    intro l
    cases l with
    | nil => rfl
    | cons x _ => exact x.2.2.1.elim
  have hboxes : ∀ l : List ((ℝ × ℝ) × emptySignature.Mor), l = [] := by
    intro l
    cases l with
    | nil => rfl
    | cons x _ => exact x.2.elim
  have : Subsingleton emptySignature.Mor := inferInstanceAs (Subsingleton PEmpty)
  have hiso : ∀ D E : Diagram emptySignature, D.PlanarIsotopic E := fun D E =>
    Diagram.planarIsotopic_of_length_boxes_eq (hedges _) (hedges _)
      (by rw [hboxes D.boxes, hboxes E.boxes])
  constructor
  · rintro ⟨-, -, -, -, -, rep, h1, h2, h3, h4, h5, -⟩ f g
    obtain ⟨D, hD⟩ := h3 f
    obtain ⟨E, hE⟩ := h3 g
    exact h5 f g E ((h4 f D E hD).2 (hiso D E)) hE
  · intro hsub
    have hhom : ∀ {X Y : List (emptySignature.Obj × ℤ)} (f g : X ⟶ Y), f = g := by
      intro X Y
      obtain rfl := hobj X (𝟙_ _)
      obtain rfl := hobj Y (𝟙_ _)
      exact hsub
    refine ⟨fun _ _ => hobj _ _, hobj _ _, fun _ => hobj _ _, fun _ => hobj _ _,
      fun _ => hobj _ _, fun _ _ => True, fun _ _ _ => ⟨hobj _ _, hobj _ _⟩,
      fun D => ⟨eqToHom (hobj _ _), trivial⟩,
      fun _ => ⟨Diagram.emptyRect _ 0 1 0 1 zero_lt_one zero_lt_one, trivial⟩,
      fun _ D D' _ => ⟨fun _ => hiso D D', fun _ => trivial⟩,
      fun f g _ _ _ => hhom f g, fun _ _ _ _ _ _ _ _ => trivial,
      fun _ _ => ⟨Diagram.emptyRect _ 0 1 0 1 zero_lt_one zero_lt_one,
        Diagram.emptyRect _ 1 2 0 1 one_lt_two zero_lt_one,
        Diagram.emptyRect _ 0 2 0 1 zero_lt_two zero_lt_one, trivial, trivial,
        rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp [Diagram.emptyRect, Diagram.ofBoxes],
        fun _ => by simp [Diagram.emptyRect, Diagram.ofBoxes]⟩,
      fun _ _ _ _ _ _ _ _ => trivial,
      fun _ _ => ⟨Diagram.emptyRect _ 0 1 2 3 zero_lt_one (by norm_num),
        Diagram.emptyRect _ 0 1 0 1 zero_lt_one zero_lt_one,
        Diagram.emptyRect _ 0 1 0 3 zero_lt_one (by norm_num), trivial, trivial,
        rfl, rfl, ?_, rfl, rfl, rfl, rfl, fun _ => by simp [Diagram.emptyRect, Diagram.ofBoxes],
        fun _ => by simp [Diagram.emptyRect, Diagram.ofBoxes]⟩,
      fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial,
      fun _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
        fun _ _ => trivial⟩,
      fun _ _ _ _ _ _ => trivial⟩
    show (1 : ℝ) ≤ 2
    norm_num

/-- The category of diagrams over the signature without any variable exists: it is the category
with one object, the empty sequence, and one morphism, the class of the empty diagrams. -/
theorem exists_isDiagramsModuloIsotopy_emptySignature :
    ∃ (_ : Category.{0} (List (emptySignature.Obj × ℤ)))
      (_ : MonoidalCategory (List (emptySignature.Obj × ℤ)))
      (_ : RigidCategory (List (emptySignature.Obj × ℤ)))
      (i : Interpretation emptySignature (List (emptySignature.Obj × ℤ))),
      (∀ f g : 𝟙_ (List (emptySignature.Obj × ℤ)) ⟶
          𝟙_ (List (emptySignature.Obj × ℤ)),
        f = g) ∧ IsDiagramsModuloIsotopy i := by
  let := scalarCategory PUnit (emptySignature.Obj × ℤ)
  let := scalarMonoidal PUnit (emptySignature.Obj × ℤ)
  let := scalarRigid PUnit (emptySignature.Obj × ℤ)
  have hsub : ∀ f g : 𝟙_ (List (emptySignature.Obj × ℤ)) ⟶
      𝟙_ (List (emptySignature.Obj × ℤ)), f = g := fun _ _ => rfl
  exact ⟨_, _, _, ⟨fun a => a.elim, fun f => f.elim⟩, hsub,
    (isDiagramsModuloIsotopy_emptySignature_iff _).2 hsub⟩

/-- Some rigid monoidal structure on the sequences of wire labels over the signature without
any variable has two distinct endomorphisms of the unit object, and it is not the category of
diagrams: it has too many morphisms. -/
theorem exists_not_isDiagramsModuloIsotopy_of_ne :
    ∃ (_ : Category.{0} (List (emptySignature.Obj × ℤ)))
      (_ : MonoidalCategory (List (emptySignature.Obj × ℤ)))
      (_ : RigidCategory (List (emptySignature.Obj × ℤ)))
      (i : Interpretation emptySignature (List (emptySignature.Obj × ℤ))),
      (∃ f g : 𝟙_ (List (emptySignature.Obj × ℤ)) ⟶
          𝟙_ (List (emptySignature.Obj × ℤ)),
        f ≠ g) ∧ ¬ IsDiagramsModuloIsotopy i := by
  let := scalarCategory ℕ (emptySignature.Obj × ℤ)
  let := scalarMonoidal ℕ (emptySignature.Obj × ℤ)
  let := scalarRigid ℕ (emptySignature.Obj × ℤ)
  have hne : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
  exact ⟨_, _, _, ⟨fun a => a.elim, fun f => f.elim⟩, ⟨(0 : ℕ), (1 : ℕ), hne⟩,
    fun h => hne ((isDiagramsModuloIsotopy_emptySignature_iff _).1 h (0 : ℕ) (1 : ℕ))⟩

/-! #### The signature with one morphism variable from the unit to the unit -/

/-- Over the signature with one morphism variable from the unit to the unit every sequence of
wire labels is empty, no diagram has an edge, and so no diagram has a turning point. -/
theorem scalarSignature_eq_nil :
    (∀ X Y : List (scalarSignature.Obj × ℤ), X = Y) ∧
      (∀ D : Diagram scalarSignature, D.edges = []) ∧
      ∀ (D : Diagram scalarSignature) (p : ℝ × ℝ), ¬ D.IsTurn p := by
  have hnil : ∀ l : List (scalarSignature.Obj × ℤ), l = [] := by
    intro l
    cases l with
    | nil => rfl
    | cons x _ => exact x.1.elim
  have hedges : ∀ l : List (Edge scalarSignature.Obj), l = [] := by
    intro l
    cases l with
    | nil => rfl
    | cons x _ => exact x.2.2.1.elim
  refine ⟨fun X Y => (hnil X).trans (hnil Y).symm, fun D => hedges _, fun D p hp => ?_⟩
  obtain ⟨-, e, he, -⟩ := hp
  rw [hedges D.edges] at he
  exact absurd he List.not_mem_nil

/-- The category of diagrams over the signature with one morphism variable from the unit to the
unit exists: its morphisms are the natural numbers, composed and multiplied by addition, and a
diagram represents the number of its boxes. -/
theorem exists_isDiagramsModuloIsotopy_scalarSignature :
    ∃ (_ : Category.{0} (List (scalarSignature.Obj × ℤ)))
      (_ : MonoidalCategory (List (scalarSignature.Obj × ℤ)))
      (_ : RigidCategory (List (scalarSignature.Obj × ℤ)))
      (i : Interpretation scalarSignature (List (scalarSignature.Obj × ℤ))),
      IsDiagramsModuloIsotopy i := by
  let := scalarCategory (Multiplicative ℕ) (scalarSignature.Obj × ℤ)
  let := scalarMonoidal (Multiplicative ℕ) (scalarSignature.Obj × ℤ)
  let := scalarRigid (Multiplicative ℕ) (scalarSignature.Obj × ℤ)
  obtain ⟨hobj, hedges, hturn⟩ := scalarSignature_eq_nil
  have : Subsingleton scalarSignature.Mor := inferInstanceAs (Subsingleton PUnit)
  have hd : (scalarSignature.dom PUnit.unit).wires = [] := rfl
  have hc : (scalarSignature.cod PUnit.unit).wires = [] := rfl
  have hcomp : ∀ D E : Diagram scalarSignature, D.right = E.left →
      ∃ F : Diagram scalarSignature, F.IsComp D E := by
    intro D E h
    obtain ⟨F, hFe, hFi, hFo, hFl, hFr, -, -, hFb⟩ := Diagram.exists_boxes_eq_append (hedges D)
      (hedges E) fun b hb b' hb' hbb => by
        have h1 := (D.box_mem b hb).2.1
        have h2 := (E.box_mem b' hb').1
        rw [hbb] at h1
        linarith
    refine ⟨F, h, ?_, ?_, ?_, ?_, ?_, fun b => ?_, fun e => ?_⟩
    · rw [Diagram.outs_eq_nil_of_edges_eq_nil (hedges D),
        Diagram.ins_eq_nil_of_edges_eq_nil (hedges E)]
    · rw [hFl]
      exact min_eq_left (by linarith [D.left_lt_right])
    · rw [hFr]
      exact max_eq_right (by linarith [E.left_lt_right])
    · rw [hFi, Diagram.ins_eq_nil_of_edges_eq_nil (hedges D)]
    · rw [hFo, Diagram.outs_eq_nil_of_edges_eq_nil (hedges E)]
    · rw [hFb]
      exact List.mem_append
    · rw [hFe, hedges D, hedges E]
      simp
  have htens : ∀ D E : Diagram scalarSignature, D.left = E.left → D.right = E.right →
      E.top ≤ D.bottom → ∃ F : Diagram scalarSignature, F.IsTensor D E := by
    intro D E hl hr h
    obtain ⟨F, hFe, hFi, hFo, hFl, hFr, -, -, hFb⟩ := Diagram.exists_boxes_eq_append (hedges D)
      (hedges E) fun b hb b' hb' hbb => by
        have h1 := (D.box_mem b hb).2.2.1
        have h2 := (E.box_mem b' hb').2.2.2
        rw [hbb] at h1
        linarith
    refine ⟨F, hl, hr, h, ?_, ?_, ?_, ?_, fun b => ?_, fun e => ?_⟩
    · rw [hFl, hl]
      exact min_self _
    · rw [hFr, hr]
      exact max_self _
    · rw [hFi, Diagram.ins_eq_nil_of_edges_eq_nil (hedges D),
        Diagram.ins_eq_nil_of_edges_eq_nil (hedges E)]
      rfl
    · rw [hFo, Diagram.outs_eq_nil_of_edges_eq_nil (hedges D),
        Diagram.outs_eq_nil_of_edges_eq_nil (hedges E)]
      rfl
    · rw [hFb]
      exact List.mem_append
    · rw [hFe, hedges D, hedges E]
      simp
  refine ⟨_, _, _, ⟨fun a => a.elim, fun _ => (Multiplicative.ofAdd (1 : ℕ) : Multiplicative ℕ)⟩,
    fun _ _ => hobj _ _, hobj _ _, fun _ => hobj _ _, fun _ => hobj _ _, fun _ => hobj _ _,
    fun {X Y} (g : Multiplicative ℕ) D => D.boxes.length = Multiplicative.toAdd g,
    fun _ _ _ => ⟨hobj _ _, hobj _ _⟩, fun D => ⟨Multiplicative.ofAdd D.boxes.length, rfl⟩,
    fun g => ?_, fun g D D' hD => ⟨fun hD' => ?_, fun hiso => ?_⟩, fun f g D hf hg => ?_,
    fun f g D E F hD hE hF => ?_, fun f g => ?_, fun f g D E F hD hE hF => ?_, fun f g => ?_,
    fun _ D hB _ _ => ?_, fun _ _ _ D hB _ _ => ?_, fun _ D hB _ _ => ?_,
    fun _ D hB _ _ => ?_, fun w => w.1.elim, fun _ D hB _ _ _ => ?_⟩
  · exact ⟨Diagram.row scalarSignature PUnit.unit hd hc 0 (Multiplicative.toAdd g + 1) 0
      (Multiplicative.toAdd g) (by simp), Diagram.length_boxes_row _ _ _ _ _ _ _ _⟩
  · exact Diagram.planarIsotopic_of_length_boxes_eq (hedges D) (hedges D') (hD.trans hD'.symm)
  · exact hiso.length_boxes_eq.symm.trans hD
  · exact Multiplicative.toAdd.injective (hf.symm.trans hg)
  · have h := Diagram.length_boxes_eq_add hF.2.2.2.2.2.2.1 fun b hb hb' => by
      have h1 := (D.box_mem b hb).2.1
      have h2 := (E.box_mem b hb').1
      have h3 : D.right = E.left := hF.1
      linarith
    show F.boxes.length = Multiplicative.toAdd f + Multiplicative.toAdd g
    rw [h, hD, hE]
  · obtain ⟨F, hF⟩ := hcomp
      (Diagram.row scalarSignature PUnit.unit hd hc 0 (Multiplicative.toAdd f + 1) 0
        (Multiplicative.toAdd f) (by simp))
      (Diagram.row scalarSignature PUnit.unit hd hc (Multiplicative.toAdd f + 1)
        (Multiplicative.toAdd f + 1 + Multiplicative.toAdd g + 1) 0 (Multiplicative.toAdd g)
        (by simp)) rfl
    exact ⟨_, _, F, Diagram.length_boxes_row _ _ _ _ _ _ _ _,
      Diagram.length_boxes_row _ _ _ _ _ _ _ _, hF⟩
  · have h := Diagram.length_boxes_eq_add hF.2.2.2.2.2.2.2.1 fun b hb hb' => by
      have h1 := (D.box_mem b hb).2.2.1
      have h2 := (E.box_mem b hb').2.2.2
      have h3 : E.top ≤ D.bottom := hF.2.2.1
      linarith
    show F.boxes.length = Multiplicative.toAdd f + Multiplicative.toAdd g
    rw [h, hD, hE]
  · have hN : ∀ m n : ℕ, (0 : ℝ) + (m : ℝ) < (m : ℝ) + (n : ℝ) + 1 ∧
        (0 : ℝ) + (n : ℝ) < (m : ℝ) + (n : ℝ) + 1 := fun m n => by
      have h1 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
    obtain ⟨F, hF⟩ := htens
      (Diagram.row scalarSignature PUnit.unit hd hc 0
        ((Multiplicative.toAdd f : ℕ) + (Multiplicative.toAdd g : ℕ) + 1) 3
        (Multiplicative.toAdd f) (hN _ _).1)
      (Diagram.row scalarSignature PUnit.unit hd hc 0
        ((Multiplicative.toAdd f : ℕ) + (Multiplicative.toAdd g : ℕ) + 1) 0
        (Multiplicative.toAdd g) (hN _ _).2) rfl rfl (by
          show (0 : ℝ) + 1 ≤ 3 - 1
          norm_num)
    exact ⟨_, _, F, Diagram.length_boxes_row _ _ _ _ _ _ _ _,
      Diagram.length_boxes_row _ _ _ _ _ _ _ _, hF⟩
  · show D.boxes.length = 0
    rw [hB]
    rfl
  · show D.boxes.length = 0
    rw [hB]
    rfl
  · show D.boxes.length = 0
    rw [hB]
    rfl
  · show D.boxes.length = 0
    rw [hB]
    rfl
  · have h1 := congrArg List.length hB
    rw [List.length_map] at h1
    exact h1

/-- In a category of diagrams over the signature with one morphism variable from the unit to the
unit, the endomorphisms of the unit object are counted by the boxes of their diagrams: some
bijection from these endomorphisms to the natural numbers sends the identity to `0`, a composite
to the sum, and the interpretation of the morphism variable to `1`. -/
theorem exists_bijective_of_isDiagramsModuloIsotopy
    [Category.{0} (List (scalarSignature.Obj × ℤ))]
    [MonoidalCategory (List (scalarSignature.Obj × ℤ))]
    [RigidCategory (List (scalarSignature.Obj × ℤ))]
    (i : Interpretation scalarSignature (List (scalarSignature.Obj × ℤ)))
    (h : IsDiagramsModuloIsotopy i) :
    ∃ e : (𝟙_ (List (scalarSignature.Obj × ℤ)) ⟶ 𝟙_ (List (scalarSignature.Obj × ℤ))) → ℕ,
      Function.Bijective e ∧ e (𝟙 _) = 0 ∧ (∀ f g, e (f ≫ g) = e f + e g) ∧
        e (i.hom PUnit.unit) = 1 := by
  obtain ⟨-, -, -, -, -, rep, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h16⟩ :=
    h
  obtain ⟨hobj, hedges, hturn⟩ := scalarSignature_eq_nil
  have : Subsingleton scalarSignature.Mor := inferInstanceAs (Subsingleton PUnit)
  have hd : (scalarSignature.dom PUnit.unit).wires = [] := rfl
  have hc : (scalarSignature.cod PUnit.unit).wires = [] := rfl
  have hrep : ∀ D : Diagram scalarSignature,
      ∃ g : 𝟙_ (List (scalarSignature.Obj × ℤ)) ⟶ 𝟙_ (List (scalarSignature.Obj × ℤ)),
        rep g D := by
    intro D
    have key : ∀ X Y : List (scalarSignature.Obj × ℤ), D.dom = X → D.cod = Y →
        ∃ g : X ⟶ Y, rep g D := by
      rintro _ _ rfl rfl
      exact h2 D
    exact key _ _ (hobj _ _) (hobj _ _)
  choose φ hφ using fun g : 𝟙_ (List (scalarSignature.Obj × ℤ)) ⟶
    𝟙_ (List (scalarSignature.Obj × ℤ)) => h3 g
  have hlen : ∀ (g : 𝟙_ (List (scalarSignature.Obj × ℤ)) ⟶ 𝟙_ (List (scalarSignature.Obj × ℤ)))
      (D : Diagram scalarSignature), rep g D → (φ g).boxes.length = D.boxes.length :=
    fun g D hD => ((h4 g (φ g) D (hφ g)).1 hD).length_boxes_eq
  refine ⟨fun g => (φ g).boxes.length, ⟨fun f g hfg => ?_, fun n => ?_⟩, ?_, fun f g => ?_, ?_⟩
  · have hiso := Diagram.planarIsotopic_of_length_boxes_eq (hedges (φ f)) (hedges (φ g)) hfg
    exact h5 f g (φ g) ((h4 f _ _ (hφ f)).2 hiso) (hφ g)
  · obtain ⟨g, hg⟩ := hrep (Diagram.row scalarSignature PUnit.unit hd hc 0 (n + 1) 0 n (by simp))
    exact ⟨g, (hlen g _ hg).trans (Diagram.length_boxes_row _ _ _ _ _ _ _ _)⟩
  · exact hlen _ _ (h10 _ (Diagram.emptyRect scalarSignature 0 1 0 1 zero_lt_one zero_lt_one)
      rfl (hturn _) (hobj _ _))
  · obtain ⟨D, E, F, hD, hE, hF⟩ := h7 f g
    show (φ (f ≫ g)).boxes.length = (φ f).boxes.length + (φ g).boxes.length
    rw [hlen _ _ (h6 f g D E F hD hE hF), hlen _ _ hD, hlen _ _ hE]
    exact Diagram.length_boxes_eq_add hF.2.2.2.2.2.2.1 fun b hb hb' => by
      have h1 := (D.box_mem b hb).2.1
      have h2 := (E.box_mem b hb').1
      have h3 : D.right = E.left := hF.1
      linarith
  · have hB := h16 PUnit.unit
      (Diagram.row scalarSignature PUnit.unit hd hc 0 2 0 1 (by norm_num))
      (by simp [Diagram.row, Diagram.ofBoxes]) (hturn _) (hobj _ _) (hobj _ _)
    exact (hlen _ _ hB).trans (Diagram.length_boxes_row _ _ _ _ _ _ _ _)

/-- Over the signature with one morphism variable from the unit to the unit, a rigid monoidal
structure in which the unit object has only one endomorphism is not the category of diagrams:
the box would be the identity, but a diagram with one box is not planar isotopic to the empty
diagram. -/
theorem not_isDiagramsModuloIsotopy_of_subsingleton_end
    [Category.{0} (List (scalarSignature.Obj × ℤ))]
    [MonoidalCategory (List (scalarSignature.Obj × ℤ))]
    [RigidCategory (List (scalarSignature.Obj × ℤ))]
    (i : Interpretation scalarSignature (List (scalarSignature.Obj × ℤ)))
    (hsub : ∀ f g : 𝟙_ (List (scalarSignature.Obj × ℤ)) ⟶
        𝟙_ (List (scalarSignature.Obj × ℤ)),
      f = g) :
    ¬ IsDiagramsModuloIsotopy i := by
  intro h
  obtain ⟨e, -, h0, -, h1⟩ := exists_bijective_of_isDiagramsModuloIsotopy i h
  rw [hsub (i.hom PUnit.unit) (𝟙 _), h0] at h1
  exact zero_ne_one h1

/-- Some rigid monoidal structure on the sequences of wire labels is not the category of
diagrams: over the signature with one morphism variable from the unit to the unit there is a
structure with a single endomorphism of the unit object, and it is not the category of
diagrams. -/
theorem exists_not_isDiagramsModuloIsotopy_of_subsingleton_end :
    ∃ (_ : Category.{0} (List (scalarSignature.Obj × ℤ)))
      (_ : MonoidalCategory (List (scalarSignature.Obj × ℤ)))
      (_ : RigidCategory (List (scalarSignature.Obj × ℤ)))
      (i : Interpretation scalarSignature (List (scalarSignature.Obj × ℤ))),
      (∀ f g : 𝟙_ (List (scalarSignature.Obj × ℤ)) ⟶
          𝟙_ (List (scalarSignature.Obj × ℤ)),
        f = g) ∧ ¬ IsDiagramsModuloIsotopy i := by
  let := scalarCategory PUnit (scalarSignature.Obj × ℤ)
  let := scalarMonoidal PUnit (scalarSignature.Obj × ℤ)
  let := scalarRigid PUnit (scalarSignature.Obj × ℤ)
  have hsub : ∀ f g : 𝟙_ (List (scalarSignature.Obj × ℤ)) ⟶
      𝟙_ (List (scalarSignature.Obj × ℤ)), f = g := fun _ _ => rfl
  exact ⟨_, _, _, ⟨fun a => a.elim, fun _ => PUnit.unit⟩, hsub,
    not_isDiagramsModuloIsotopy_of_subsingleton_end _ hsub⟩

end Scalar

/-! ### Signatures with wires -/

section Existence

/-- Over every signature the category of diagrams modulo planar isotopy exists: the sequences
of wire labels carry a rigid monoidal structure and an interpretation of the signature which
are the category of diagrams.  This is one half of the freeness theorem of Joyal and Street;
with it every consequence of `IsDiagramsModuloIsotopy` proved above is a statement about a category
that exists, also when the signature has object variables, so that the diagrams have wires,
caps and cups. -/
theorem exists_isDiagramsModuloIsotopy (S : Signature.{u}) :
    ∃ (_ : Category.{u} (List (S.Obj × ℤ))) (_ : MonoidalCategory (List (S.Obj × ℤ)))
      (_ : RigidCategory (List (S.Obj × ℤ))) (i : Interpretation S (List (S.Obj × ℤ))),
      IsDiagramsModuloIsotopy i := by
  exact ⟨_, _, _, _, isDiagramsModuloIsotopy_wordInterp S⟩

/-- The signature with one object variable and without morphism variables: its diagrams
consist of wires, which may turn back. -/
def wireSignature : Signature.{0} := ⟨PUnit, PEmpty, fun f => f.elim, fun f => f.elim⟩

/-- The category of diagrams over the signature with one object variable exists.  In it the
object variable is the wire with the winding number `0`, the right dual of this wire is the
wire with the winding number `1`, its left dual is the wire with the winding number `-1`, and
the unit object is the empty sequence. -/
theorem exists_isDiagramsModuloIsotopy_wireSignature :
    ∃ (_ : Category.{0} (List (wireSignature.Obj × ℤ)))
      (_ : MonoidalCategory (List (wireSignature.Obj × ℤ)))
      (_ : RigidCategory (List (wireSignature.Obj × ℤ)))
      (i : Interpretation wireSignature (List (wireSignature.Obj × ℤ))),
      IsDiagramsModuloIsotopy i ∧ i.obj PUnit.unit = [(PUnit.unit, 0)] ∧
        ([(PUnit.unit, 0)] : List (wireSignature.Obj × ℤ))ᘁ = [(PUnit.unit, 1)] ∧
        (ᘁ([(PUnit.unit, 0)] : List (wireSignature.Obj × ℤ))) = [(PUnit.unit, -1)] ∧
        𝟙_ (List (wireSignature.Obj × ℤ)) = [] := by
  obtain ⟨c, m, r, i, h⟩ := exists_isDiagramsModuloIsotopy wireSignature
  refine ⟨c, m, r, i, h, h.2.2.2.2.1 _, ?_, ?_, h.2.1⟩
  · rw [h.2.2.1]
    rfl
  · rw [h.2.2.2.1]
    rfl

/-- In the category of diagrams over the signature with one object variable the duals and the
tensor product of objects are those of the pictures.  The cap on the wire with the winding
number `0`, whose upper wire has the winding number `1`, is a diagram of the evaluation of the
right dual of the wire `(a, 0)` and of the evaluation of the left dual of the wire `(a, 1)`: its
inputs are the right dual of `(a, 0)` followed by `(a, 0)`, they are also `(a, 1)` followed by
the left dual of `(a, 1)`, and its codomain is the unit object. -/
theorem exists_cap_wireSignature :
    ∃ (_ : Category.{0} (List (wireSignature.Obj × ℤ)))
      (_ : MonoidalCategory (List (wireSignature.Obj × ℤ)))
      (_ : RigidCategory (List (wireSignature.Obj × ℤ)))
      (i : Interpretation wireSignature (List (wireSignature.Obj × ℤ))),
      IsDiagramsModuloIsotopy i ∧
        ∃ K : Diagram wireSignature,
          K.edges = [((1 / 2, 1 / 2), (0, 1), PUnit.unit, 1),
            ((0, 0), (1 / 2, 1 / 2), PUnit.unit, 0)] ∧ K.boxes = [] ∧
          K.dom = ([(PUnit.unit, 0)] : List (wireSignature.Obj × ℤ))ᘁ ⊗ [(PUnit.unit, 0)] ∧
          K.dom = ([(PUnit.unit, 1)] : List (wireSignature.Obj × ℤ)) ⊗
            (ᘁ([(PUnit.unit, 1)] : List (wireSignature.Obj × ℤ)) : List (wireSignature.Obj × ℤ)) ∧
          K.cod = 𝟙_ (List (wireSignature.Obj × ℤ)) := by
  obtain ⟨c, m, r, i, h⟩ := exists_isDiagramsModuloIsotopy wireSignature
  obtain ⟨K, hKe, hKb, hKd, hKc, -⟩ := isTurn_cap wireSignature PUnit.unit
  obtain ⟨htensor, hunit, hright, hleft, -⟩ := id h
  refine ⟨c, m, r, i, h, K, hKe, hKb, ?_, ?_, ?_⟩
  · rw [hKd, htensor, hright]
    rfl
  · rw [hKd, htensor, hleft]
    rfl
  · rw [hKc, hunit]

/-- In the category of diagrams over the signature with one object variable the tensor product
of objects is that of the pictures: when a diagram of the wire `(a, 0)` is drawn above a diagram
of the wire `(a, 1)`, the inputs of the whole are the tensor product of the two wires in this
order. -/
theorem exists_stack_wireSignature :
    ∃ (_ : Category.{0} (List (wireSignature.Obj × ℤ)))
      (_ : MonoidalCategory (List (wireSignature.Obj × ℤ)))
      (_ : RigidCategory (List (wireSignature.Obj × ℤ)))
      (i : Interpretation wireSignature (List (wireSignature.Obj × ℤ))),
      IsDiagramsModuloIsotopy i ∧
        ∃ D E F : Diagram wireSignature, D.dom = [(PUnit.unit, 0)] ∧ E.dom = [(PUnit.unit, 1)] ∧
          F.IsTensor D E ∧ F.dom = D.dom ⊗ E.dom := by
  obtain ⟨c, m, r, i, h⟩ := exists_isDiagramsModuloIsotopy wireSignature
  obtain ⟨-, -, -, -, -, rep, h1, -, -, -, -, -, -, h8, h9, -⟩ := id h
  obtain ⟨D, E, F, hD, hE, hF⟩ := h9 (𝟙 ([(PUnit.unit, 0)] : List (wireSignature.Obj × ℤ)))
    (𝟙 ([(PUnit.unit, 1)] : List (wireSignature.Obj × ℤ)))
  have hFr := h8 _ _ D E F hD hE hF
  refine ⟨c, m, r, i, h, D, E, F, (h1 _ D hD).1, (h1 _ E hE).1, hF, ?_⟩
  rw [(h1 _ F hFr).1, (h1 _ D hD).1, (h1 _ E hE).1]

/-- Over the signature with one object variable a wire cannot end: no category of diagrams has
a morphism from the wire to the unit object. -/
theorem isEmpty_hom_wire_unit [Category.{0} (List (wireSignature.Obj × ℤ))]
    [MonoidalCategory (List (wireSignature.Obj × ℤ))]
    [RigidCategory (List (wireSignature.Obj × ℤ))]
    (i : Interpretation wireSignature (List (wireSignature.Obj × ℤ)))
    (h : IsDiagramsModuloIsotopy i) :
    IsEmpty (([(PUnit.unit, 0)] : List (wireSignature.Obj × ℤ)) ⟶
      𝟙_ (List (wireSignature.Obj × ℤ))) := by
  have : IsEmpty wireSignature.Mor := inferInstanceAs (IsEmpty PEmpty)
  refine ⟨fun f => ?_⟩
  have h1 := even_length_add_length_of_hom h f
  rw [h.2.1] at h1
  exact absurd h1 (by decide)

/-- Some rigid monoidal structure on the sequences of wire labels over the signature with one
object variable is not the category of diagrams: the structure with one morphism between any
two sequences in which the wire `(a, 0)` is its own right dual.  In a category of diagrams the
right dual of this wire is the wire `(a, 1)`. -/
theorem exists_not_isDiagramsModuloIsotopy_wireSignature :
    ∃ (_ : Category.{0} (List (wireSignature.Obj × ℤ)))
      (_ : MonoidalCategory (List (wireSignature.Obj × ℤ)))
      (_ : RigidCategory (List (wireSignature.Obj × ℤ)))
      (i : Interpretation wireSignature (List (wireSignature.Obj × ℤ))),
      ([(PUnit.unit, 0)] : List (wireSignature.Obj × ℤ))ᘁ = [(PUnit.unit, 0)] ∧
        ¬ IsDiagramsModuloIsotopy i := by
  let := scalarCategory PUnit (wireSignature.Obj × ℤ)
  let := scalarMonoidal PUnit (wireSignature.Obj × ℤ)
  let := scalarRigid PUnit (wireSignature.Obj × ℤ)
  refine ⟨_, _, _, ⟨fun a => [(a, 0)], fun f => f.elim⟩, rfl, fun h => ?_⟩
  have h1 := h.2.2.1 [(PUnit.unit, 0)]
  have h2 : ([(PUnit.unit, 0)] : List (wireSignature.Obj × ℤ)) = [(PUnit.unit, 0 + 1)] := h1
  have h3 : (0 : ℤ) = 0 + 1 := congrArg Prod.snd (List.head_eq_of_cons_eq h2)
  norm_num at h3

end Existence

/-! ### Uniqueness -/

section Uniqueness

/-- In a diagram with a single node, two edges with distinct winding numbers of which one ends
where the other starts meet at the node. -/
theorem eq_node_of_tgt_eq_src {S : Signature.{u}} {x₀ x₁ : ℝ} {v : ℝ × ℝ}
    {L R : List ((S.Obj × ℤ) × ℝ)} {bx : List ((ℝ × ℝ) × S.Mor)}
    (h : Diagram.NodeOK S x₀ x₁ v L R bx) {e e' : Edge S.Obj}
    (he : e ∈ (Diagram.nodeD x₀ x₁ v L R bx h).edges)
    (he' : e' ∈ (Diagram.nodeD x₀ x₁ v L R bx h).edges) {p : ℝ × ℝ} (h2 : e.tgt = p)
    (h3 : e'.src = p) (hne : e.num ≠ e'.num) : p = v := by
  by_contra hpv
  exact hne (congrArg Edge.num (eq_of_endsAt_of_mem_nodeEdges h.1 h.2.1 h.2.2.1 h.2.2.2.1 he he'
    hpv (Or.inr h2) (Or.inl h3)))

/-- Every morphism variable has a diagram with one box and no turning point whose inputs and
outputs are the wires of its domain and of its codomain. -/
theorem exists_box {S : Signature.{u}} (f : S.Mor) :
    ∃ D : Diagram S, D.boxes.map Prod.snd = [f] ∧ (∀ p, ¬ D.IsTurn p) ∧
      D.dom = (S.dom f).wires ∧ D.cod = (S.cod f).wires := by
  have hOK : Diagram.NodeOK S 0 2 (1, 0) (Diagram.legs (S.dom f).wires (Diagram.canon 0))
      (Diagram.legs (S.cod f).wires (Diagram.canon 0)) [((1, 0), f)] :=
    ⟨by norm_num, by norm_num, Diagram.legs_map_snd_pairwise (Diagram.canon_decr 0 _),
      Diagram.legs_map_snd_pairwise (Diagram.canon_decr 0 _),
      Or.inl ⟨f, rfl, Diagram.legs_map_fst _ _, Diagram.legs_map_fst _ _⟩⟩
  refine ⟨Diagram.nodeD 0 2 (1, 0) _ _ _ hOK, rfl, fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨hbox, e, he, e', he', h2, h3, hne⟩ := hp
    rw [eq_node_of_tgt_eq_src hOK he he' h2 h3 hne] at hbox
    exact hbox (List.mem_singleton_self _)
  · show ((Diagram.legs (S.dom f).wires (Diagram.canon 0)).map fun c => (c.2, c.1)).map
      Prod.snd = _
    rw [Diagram.legs_map_swap, Diagram.hts_map_snd]
  · show ((Diagram.legs (S.cod f).wires (Diagram.canon 0)).map fun c => (c.2, c.1)).map
      Prod.snd = _
    rw [Diagram.legs_map_swap, Diagram.hts_map_snd]

/-- Every wire has a cap: a diagram without boxes and with at most one turning point whose
inputs are the wire `(a, n + 1)` above the wire `(a, n)` and which has no output. -/
theorem exists_cap {S : Signature.{u}} (w : S.Obj × ℤ) :
    ∃ D : Diagram S, D.boxes = [] ∧ (∀ p q, D.IsTurn p → D.IsTurn q → p = q) ∧
      D.dom = [(w.1, w.2 + 1), w] ∧ D.cod = [] := by
  have hOK : Diagram.NodeOK S 0 1 (1 / 2, 1 / 2) [((w.1, w.2 + 1), 1), (w, 0)] [] [] :=
    ⟨by norm_num, by norm_num, by simp, by simp, Or.inr (Or.inl ⟨rfl, w, 1, 0, rfl, rfl⟩)⟩
  refine ⟨Diagram.nodeD 0 1 (1 / 2, 1 / 2) _ _ _ hOK, rfl, ?_, rfl, rfl⟩
  rintro p q ⟨-, e, he, e', he', h2, h3, hne⟩ ⟨-, d, hd, d', hd', k2, k3, kne⟩
  exact (eq_node_of_tgt_eq_src hOK he he' h2 h3 hne).trans
    (eq_node_of_tgt_eq_src hOK hd hd' k2 k3 kne).symm

/-- Every wire has a cup: a diagram without boxes and with at most one turning point which has
no input and whose outputs are the wire `(a, n)` above the wire `(a, n + 1)`. -/
theorem exists_cup {S : Signature.{u}} (w : S.Obj × ℤ) :
    ∃ D : Diagram S, D.boxes = [] ∧ (∀ p q, D.IsTurn p → D.IsTurn q → p = q) ∧
      D.dom = [] ∧ D.cod = [w, (w.1, w.2 + 1)] := by
  have hOK : Diagram.NodeOK S 0 1 (1 / 2, 1 / 2) [] [(w, 1), ((w.1, w.2 + 1), 0)] [] :=
    ⟨by norm_num, by norm_num, by simp, by simp,
      Or.inr (Or.inr (Or.inl ⟨rfl, w, 1, 0, rfl, rfl⟩))⟩
  refine ⟨Diagram.nodeD 0 1 (1 / 2, 1 / 2) _ _ _ hOK, rfl, ?_, rfl, rfl⟩
  rintro p q ⟨-, e, he, e', he', h2, h3, hne⟩ ⟨-, d, hd, d', hd', k2, k3, kne⟩
  exact (eq_node_of_tgt_eq_src hOK he he' h2 h3 hne).trans
    (eq_node_of_tgt_eq_src hOK hd hd' k2 k3 kne).symm

/-- Two relations between morphisms and diagrams, each of which makes the morphisms of its
category the classes of diagrams for one and the same equivalence relation: every morphism of
the first category has a morphism of the second that is represented by the same diagrams. -/
theorem exists_forall_rep_of_rep {L Dg : Type*} {Hom₁ Hom₂ : L → L → Type*}
    (dom cod : Dg → L) (iso : Dg → Dg → Prop)
    (rep₁ : ∀ {X Y : L}, Hom₁ X Y → Dg → Prop)
    (rep₂ : ∀ {X Y : L}, Hom₂ X Y → Dg → Prop)
    (a1 : ∀ {X Y : L} (f : Hom₁ X Y) (D : Dg), rep₁ f D → dom D = X ∧ cod D = Y)
    (a3 : ∀ {X Y : L} (f : Hom₁ X Y), ∃ D : Dg, rep₁ f D)
    (a4 : ∀ {X Y : L} (f : Hom₁ X Y) (D D' : Dg), rep₁ f D → (rep₁ f D' ↔ iso D D'))
    (b2 : ∀ D : Dg, ∃ g : Hom₂ (dom D) (cod D), rep₂ g D)
    (b4 : ∀ {X Y : L} (g : Hom₂ X Y) (D D' : Dg), rep₂ g D → (rep₂ g D' ↔ iso D D'))
    {X Y : L} (f : Hom₁ X Y) : ∃ g : Hom₂ X Y, ∀ D : Dg, rep₁ f D → rep₂ g D := by
  obtain ⟨D, hD⟩ := a3 f
  obtain ⟨rfl, rfl⟩ := a1 f D hD
  obtain ⟨g, hg⟩ := b2 D
  exact ⟨g, fun D' hD' => (b4 g D D' hg).2 ((a4 f D D' hD).1 hD')⟩

/-- A copy of the type of the sequences of wire labels over `S`, to carry a second rigid
monoidal structure. -/
def Copy (S : Signature.{u}) : Type u := List (S.Obj × ℤ)

/-- A sequence of wire labels, as an object of the second structure. -/
def Copy.of {S : Signature.{u}} (X : List (S.Obj × ℤ)) : Copy S := X

/-- The property of a family `e` of bijections between the morphisms of two rigid monoidal
structures on the sequences of wire labels over `S` (the second one is put on the copy) of
being an isomorphism of the two structures: `e` preserves identities, composition and the
tensor product, and carries to each other the associators, the unitors, the interpretations of
every morphism variable, and the evaluations and coevaluations of the right and of the left
dual of every single wire.  Heterogeneous equality is used wherever the two sides have the
same type only once the tensor products and the duals of the objects are known to agree. -/
def IsStructureIso {S : Signature.{u}}
    [Category.{u} (List (S.Obj × ℤ))] [MonoidalCategory (List (S.Obj × ℤ))]
    [RigidCategory (List (S.Obj × ℤ))] [Category.{u} (Copy S)]
    [MonoidalCategory (Copy S)] [RigidCategory (Copy S)]
    (i : Interpretation S (List (S.Obj × ℤ))) (j : Interpretation S (Copy S))
    (e : ∀ X Y : List (S.Obj × ℤ), (X ⟶ Y) ≃ (Copy.of X ⟶ Copy.of Y)) : Prop :=
  (∀ X, e X X (𝟙 X) = 𝟙 (Copy.of X)) ∧
  (∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z), e X Z (f ≫ g) = e X Y f ≫ e Y Z g) ∧
  (∀ X Y X' Y' (f : X ⟶ Y) (g : X' ⟶ Y'), HEq (e _ _ (f ⊗ₘ g)) (e X Y f ⊗ₘ e X' Y' g)) ∧
  (∀ X Y Z, HEq (e _ _ (α_ X Y Z).hom) (α_ (Copy.of X) (Copy.of Y) (Copy.of Z)).hom) ∧
  (∀ X, HEq (e _ _ (λ_ X).hom) (λ_ (Copy.of X)).hom) ∧
  (∀ X, HEq (e _ _ (ρ_ X).hom) (ρ_ (Copy.of X)).hom) ∧
  (∀ f : S.Mor, HEq (e _ _ (i.hom f)) (j.hom f)) ∧
  (∀ w : S.Obj × ℤ, HEq (e _ _ (ε_ [w] ([w] : List (S.Obj × ℤ))ᘁ))
    (ε_ (Copy.of [w]) (Copy.of [w])ᘁ)) ∧
  (∀ w : S.Obj × ℤ, HEq (e _ _ (η_ [w] ([w] : List (S.Obj × ℤ))ᘁ))
    (η_ (Copy.of [w]) (Copy.of [w])ᘁ)) ∧
  (∀ w : S.Obj × ℤ, HEq (e _ _ (ε_ (ᘁ[w] : List (S.Obj × ℤ)) [w]))
    (ε_ (ᘁ(Copy.of [w]) : Copy S) (Copy.of [w]))) ∧
  ∀ w : S.Obj × ℤ, HEq (e _ _ (η_ (ᘁ[w] : List (S.Obj × ℤ)) [w]))
    (η_ (ᘁ(Copy.of [w]) : Copy S) (Copy.of [w]))

/-- The category of diagrams over a signature is unique: two rigid monoidal structures on the
sequences of wire labels that are both the category of diagrams (the second one is put on a
copy of the type of objects) have their morphisms in bijection by an isomorphism of the two
structures.  So they differ by an isomorphism of categories that is the identity on objects
and respects the tensor product, the structure maps, the interpretations of the morphism
variables and the duality maps of single wires. -/
theorem exists_isStructureIso_of_isDiagramsModuloIsotopy {S : Signature.{u}}
    [Category.{u} (List (S.Obj × ℤ))] [MonoidalCategory (List (S.Obj × ℤ))]
    [RigidCategory (List (S.Obj × ℤ))] [c : Category.{u} (Copy S)]
    [m : MonoidalCategory (Copy S)] [r : RigidCategory (Copy S)]
    (i : Interpretation S (List (S.Obj × ℤ))) (j : Interpretation S (Copy S))
    (h : IsDiagramsModuloIsotopy i) (h' : @IsDiagramsModuloIsotopy S c m r j) :
    ∃ e : ∀ X Y : List (S.Obj × ℤ), (X ⟶ Y) ≃ (Copy.of X ⟶ Copy.of Y),
      IsStructureIso i j e := by
  have a15 := h.eval_eq_wires
  have b15 := @IsDiagramsModuloIsotopy.eval_eq_wires S c m r j h'
  obtain ⟨ht₁, hu₁, hr₁, hl₁, -, rep₁, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    a14, a16⟩ := h
  obtain ⟨ht₂, hu₂, hr₂, hl₂, -, rep₂, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
    b14, b16⟩ := h'
  have hφ : ∀ (X Y : List (S.Obj × ℤ)) (f : X ⟶ Y),
      ∃ g : Copy.of X ⟶ Copy.of Y, ∀ D : Diagram S, rep₁ f D → rep₂ g D := fun X Y f =>
    exists_forall_rep_of_rep Diagram.dom Diagram.cod Diagram.PlanarIsotopic @rep₁ @rep₂ @a1 @a3
      @a4 b2 @b4 f
  have hψ : ∀ (X Y : List (S.Obj × ℤ)) (g : Copy.of X ⟶ Copy.of Y),
      ∃ f : X ⟶ Y, ∀ D : Diagram S, rep₂ g D → rep₁ f D := fun X Y g =>
    exists_forall_rep_of_rep Diagram.dom Diagram.cod Diagram.PlanarIsotopic @rep₂ @rep₁ @b1 @b3
      @b4 a2 @a4 g
  choose φ hφ using hφ
  choose ψ hψ using hψ
  have heq : ∀ {P Q P' Q' : Copy S} (k : P ⟶ Q) (k' : P' ⟶ Q') (D : Diagram S),
      rep₂ k D → rep₂ k' D → HEq k k' := by
    intro P Q P' Q' k k' D hk hk'
    obtain ⟨rfl, rfl⟩ := b1 k D hk
    obtain ⟨rfl, rfl⟩ := b1 k' D hk'
    exact heq_of_eq (b5 k k' D hk hk')
  have straight : ∀ X : List (S.Obj × ℤ), ∃ D : Diagram S, D.boxes = [] ∧
      (∀ p, ¬ D.IsTurn p) ∧ D.dom = X := by
    intro X
    have hok : Diagram.StripOK 0 1 X.length (Diagram.canon 0) (Diagram.canon 0) :=
      ⟨zero_lt_one, Diagram.canon_decr 0 _, Diagram.canon_decr 0 _⟩
    exact ⟨Diagram.strip 0 1 X (Diagram.canon 0) (Diagram.canon 0), Diagram.strip_boxes,
      Diagram.strip_not_isTurn hok, by
        rw [Diagram.dom, Diagram.strip_ins hok, Diagram.hts_map_snd]⟩
  have hφψ : ∀ (X Y : List (S.Obj × ℤ)) (f : X ⟶ Y), ψ X Y (φ X Y f) = f := by
    intro X Y f
    obtain ⟨D, hD⟩ := a3 f
    exact a5 _ f D (hψ _ _ _ D (hφ _ _ f D hD)) hD
  have hψφ : ∀ (X Y : List (S.Obj × ℤ)) (g : Copy.of X ⟶ Copy.of Y),
      φ X Y (ψ X Y g) = g := by
    intro X Y g
    obtain ⟨D, hD⟩ := b3 g
    exact b5 _ g D (hφ _ _ _ D (hψ _ _ g D hD)) hD
  refine ⟨fun X Y => ⟨φ X Y, ψ X Y, hφψ X Y, hψφ X Y⟩, ?_⟩
  unfold IsStructureIso
  refine ⟨fun X => ?_,
    fun X Y Z f g => ?_, fun X Y X' Y' f g => ?_, fun X Y Z => ?_, fun X => ?_, fun X => ?_,
    fun f => ?_, fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · obtain ⟨D, hb, ht, hd⟩ := straight X
    exact b5 _ _ D (hφ _ _ _ D (a10 X D hb ht hd)) (b10 X D hb ht hd)
  · obtain ⟨D, E, F, hD, hE, hF⟩ := a7 f g
    exact b5 _ _ F (hφ _ _ _ F (a6 f g D E F hD hE hF))
      (b6 _ _ D E F (hφ _ _ f D hD) (hφ _ _ g E hE) hF)
  · obtain ⟨D, E, F, hD, hE, hF⟩ := a9 f g
    exact heq _ _ F (hφ _ _ _ F (a8 f g D E F hD hE hF))
      (b8 _ _ D E F (hφ _ _ f D hD) (hφ _ _ g E hE) hF)
  · obtain ⟨D, hb, ht, hd⟩ := straight ((X ++ Y) ++ Z)
    exact heq _ _ D (hφ _ _ _ D (a11 X Y Z D hb ht (by rw [ht₁, ht₁]; exact hd)))
      (b11 X Y Z D hb ht (by rw [ht₂, ht₂]; exact hd))
  · obtain ⟨D, hb, ht, hd⟩ := straight X
    exact heq _ _ D (hφ _ _ _ D (a12 X D hb ht (by rw [ht₁, hu₁]; exact hd)))
      (b12 X D hb ht (by rw [ht₂, hu₂]; exact hd))
  · obtain ⟨D, hb, ht, hd⟩ := straight (X ++ [])
    exact heq _ _ D (hφ _ _ _ D (a13 X D hb ht (by rw [ht₁, hu₁]; exact hd)))
      (b13 X D hb ht (by rw [ht₂, hu₂]; exact hd))
  · obtain ⟨D, hb, ht, hd, hc⟩ := exists_box f
    exact heq _ _ D (hφ _ _ _ D (a16 f D hb ht (by rw [a15]; exact hd) (by rw [a15]; exact hc)))
      (b16 f D hb ht (by rw [b15]; exact hd) (by rw [b15]; exact hc))
  · obtain ⟨D, hb, ht, hd, hc⟩ := exists_cap w
    exact heq _ _ D
      (hφ _ _ _ D ((a14 w D hb ht).1 (by rw [ht₁, hr₁]; exact hd) (by rw [hu₁]; exact hc)))
      ((b14 w D hb ht).1 (by rw [ht₂, hr₂]; exact hd) (by rw [hu₂]; exact hc))
  · obtain ⟨D, hb, ht, hd, hc⟩ := exists_cup w
    exact heq _ _ D
      (hφ _ _ _ D ((a14 w D hb ht).2.1 (by rw [hu₁]; exact hd) (by rw [ht₁, hr₁]; exact hc)))
      ((b14 w D hb ht).2.1 (by rw [hu₂]; exact hd) (by rw [ht₂, hr₂]; exact hc))
  · obtain ⟨D, hb, ht, hd, hc⟩ := exists_cap (w.1, w.2 - 1)
    have hd' : D.dom = [w, (w.1, w.2 - 1)] := by rw [hd, sub_add_cancel]
    exact heq _ _ D
      (hφ _ _ _ D ((a14 w D hb ht).2.2.1 (by rw [ht₁, hl₁]; exact hd')
        (by rw [hu₁]; exact hc)))
      ((b14 w D hb ht).2.2.1 (by rw [ht₂, hl₂]; exact hd') (by rw [hu₂]; exact hc))
  · obtain ⟨D, hb, ht, hd, hc⟩ := exists_cup (w.1, w.2 - 1)
    have hc' : D.cod = [(w.1, w.2 - 1), w] := by rw [hc, sub_add_cancel]
    exact heq _ _ D
      (hφ _ _ _ D ((a14 w D hb ht).2.2.2 (by rw [hu₁]; exact hd)
        (by rw [ht₁, hl₁]; exact hc')))
      ((b14 w D hb ht).2.2.2 (by rw [hu₂]; exact hd) (by rw [ht₂, hl₂]; exact hc'))

end Uniqueness

/-! ### The duals -/

section Duals

variable {S : Signature.{u}} [Category.{u} (List (S.Obj × ℤ))]
  [MonoidalCategory (List (S.Obj × ℤ))] [RigidCategory (List (S.Obj × ℤ))]
  {i : Interpretation S (List (S.Obj × ℤ))}

/-- In a category of diagrams the only isomorphisms are the identities: a morphism with an
inverse joins equal sequences of wire labels and is the identity of this sequence. -/
theorem eq_eqToHom_of_isIso (h : IsDiagramsModuloIsotopy i) {X Y : List (S.Obj × ℤ)} (f : X ⟶ Y)
    [IsIso f] : ∃ hXY : X = Y, f = eqToHom hXY := by
  have hd : ∀ y : S.wordSig.Label, S.wordSig.dual (S.wordSig.dual y) ≠ y := by
    intro y hy
    have h2 : y.2 + 1 + 1 = y.2 := congrArg Prod.snd hy
    omega
  obtain ⟨e, he1, he2, -⟩ := @exists_isStructureIso_of_isDiagramsModuloIsotopy S _ _ _
    (inferInstanceAs (Category (WordCat.Obj S.wordSig)))
    (inferInstanceAs (MonoidalCategory (WordCat.Obj S.wordSig)))
    (inferInstanceAs (RigidCategory (WordCat.Obj S.wordSig))) i (wordInterp S) h
    (isDiagramsModuloIsotopy_wordInterp S)
  obtain ⟨hXY, hf⟩ := WordCat.eq_eqToHom_of_comp_eq_id hd (e X Y f) (e Y X (inv f))
    ((he2 X Y X f (inv f)).symm.trans ((congrArg (e X X) (IsIso.hom_inv_id f)).trans (he1 X)))
    ((he2 Y X Y (inv f) f).symm.trans ((congrArg (e Y Y) (IsIso.inv_hom_id f)).trans (he1 Y)))
  obtain rfl : X = Y := hXY
  exact ⟨rfl, (e X X).injective (hf.trans (he1 X).symm)⟩

/-- In a category of diagrams a right dual of an object is unique, together with its
evaluation and its coevaluation: two exact pairings of `X` with `Y` and with `Y'` have
`Y = Y'` and are equal. -/
theorem exactPairing_unique (h : IsDiagramsModuloIsotopy i) {X Y Y' : List (S.Obj × ℤ)}
    (p : ExactPairing X Y) (q : ExactPairing X Y') : Y = Y' ∧ HEq p q := by
  obtain ⟨hY, hiso⟩ := eq_eqToHom_of_isIso h (rightDualIso p q).hom
  subst hY
  refine ⟨rfl, heq_of_eq ?_⟩
  have hmate : @rightAdjointMate _ _ _ X X (@HasRightDual.mk _ _ _ X Y q)
      (@HasRightDual.mk _ _ _ X Y p) (𝟙 X) = 𝟙 Y := hiso
  have hε := @rightAdjointMate_comp_evaluation _ _ _ X X (@HasRightDual.mk _ _ _ X Y q)
    (@HasRightDual.mk _ _ _ X Y p) (𝟙 X)
  have hη := @coevaluation_comp_rightAdjointMate _ _ _ X X (@HasRightDual.mk _ _ _ X Y q)
    (@HasRightDual.mk _ _ _ X Y p) (𝟙 X)
  rw [hmate] at hε hη
  obtain ⟨pc, pe, p1, p2⟩ := p
  obtain ⟨qc, qe, q1, q2⟩ := q
  simp only [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id,
    ExactPairing.evaluation, ExactPairing.coevaluation] at hε hη
  obtain rfl : qe = pe := hε
  obtain rfl : pc = qc := hη
  rfl

/-- In a category of diagrams a left dual of an object is unique, together with its evaluation
and its coevaluation: two exact pairings of `Y` and of `Y'` with `X` have `Y = Y'` and are
equal. -/
theorem exactPairing_unique_left (h : IsDiagramsModuloIsotopy i) {X Y Y' : List (S.Obj × ℤ)}
    (p : ExactPairing Y X) (q : ExactPairing Y' X) : Y = Y' ∧ HEq p q := by
  obtain ⟨hY, -⟩ := eq_eqToHom_of_isIso h (leftDualIso p q).hom
  subst hY
  exact ⟨rfl, (exactPairing_unique h p q).2⟩

end Duals

/-- The rigid structure of a category of diagrams is determined by its monoidal structure: a
second rigid structure on the same monoidal category has the same duals, evaluations and
coevaluations, of all objects. -/
theorem rigidCategory_eq {S : Signature.{u}} [Category.{u} (List (S.Obj × ℤ))]
    [MonoidalCategory (List (S.Obj × ℤ))] [r : RigidCategory (List (S.Obj × ℤ))]
    {i : Interpretation S (List (S.Obj × ℤ))} (h : IsDiagramsModuloIsotopy i)
    (r' : RigidCategory (List (S.Obj × ℤ))) : r' = r := by
  have key : ∀ (X : List (S.Obj × ℤ)) (a b : HasRightDual X), a = b := by
    intro X a b
    cases a with | @mk Y p => ?_
    cases b with | @mk Y' q => ?_
    obtain ⟨rfl, hpq⟩ := @exactPairing_unique S _ _ r i h X Y Y' p q
    rw [eq_of_heq hpq]
  have key' : ∀ (X : List (S.Obj × ℤ)) (a b : HasLeftDual X), a = b := by
    intro X a b
    cases a with | @mk Y p => ?_
    cases b with | @mk Y' q => ?_
    obtain ⟨rfl, hpq⟩ := @exactPairing_unique_left S _ _ r i h X Y Y' p q
    rw [eq_of_heq hpq]
  clear h
  cases r with | @mk a b => ?_
  cases r' with | @mk a' b' => ?_
  cases a with | @mk rd => ?_
  cases b with | @mk ld => ?_
  cases a' with | @mk rd' => ?_
  cases b' with | @mk ld' => ?_
  obtain rfl : rd' = rd := funext fun X => key X _ _
  obtain rfl : ld' = ld := funext fun X => key' X _ _
  rfl

end Autonomous.DiagramCategorySanity
