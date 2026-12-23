/-
Tests for the 2-groupoid of nondegenerate braided fusion categories over super vector spaces.
-/
import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.HigherFusion.FusionTwo.Classification.NondegenerateSpace
import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate.Sanity
import Canon.Lemmas.ComplementaryLemmas.SuperFusion.SmallModels
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.NondegenerateSpace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NondegenerateSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Tests for `BMF1C^ndeg(sVect)`

* The components are the classes of categories under compatible braided equivalence; super vector
  spaces and their product with the toric code lie in different ones.
* Edges between vertices with trivial self-edge are the compatible braided equivalences, and every
  vertex is joined to one of these.  The self-edge of any vertex is the identity up to a unique
  isomorphism.
* Three equivalences bound a triangle exactly when the composite of two is isomorphic to the third,
  compatibly with the identifications.
* Natural isomorphisms are cells: at the product with the toric code two triangles have one
  boundary.  Where the identification is essentially surjective there is only one.
* A tetrahedron is determined by any three of its faces, and some boundaries are not filled.
* The non-trivial element of `Bℤ/2` carries constant edges to twists by the parity, which are
  different edges outside characteristic two; in characteristic two the action is trivial.
* The nerve of the category of compatible equivalences is equivariantly weakly equivalent to the
  superspace.
-/

noncomputable section

namespace HigherFusion.NondegenerateSpaceSanity

open CategoryTheory Bicategory MonoidalCategory.BraidedEquivalenceGroupoid TensorCat Simplicial
  Opposite SVectNondegenerate NondegenerateSimplex SVectNondegenerateSanity ComplementaryLemmas.SuperFusion

universe u

variable {v : Type u} [Field v] {A B C : SVectNondegenerate v}

/-- The vertex at a category with Müger centre `sVect`. -/
def vertex (A : SVectNondegenerate v) : (nondegenerateSpace v).X _⦋0⦌ :=
  ofString (ComposableArrows.mk₀ A)

/-- The edge at a compatible braided equivalence. -/
def edgeOf (f : A ⟶ B) : (nondegenerateSpace v).X _⦋1⦌ :=
  ofString (ComposableArrows.mk₁ f)

theorem δ_eq_pullback {n : ℕ} (a : Fin (n + 2)) (x : (nondegenerateSpace v).X _⦋n + 1⦌) :
    (nondegenerateSpace v).X.δ a x = NondegenerateSimplex.pullback x (face a) := rfl

/-- The source of the edge of an equivalence. -/
theorem δ_one_edgeOf (f : A ⟶ B) : (nondegenerateSpace v).X.δ 1 (edgeOf f) = vertex A :=
  (δ_eq_pullback 1 (edgeOf f)).trans ((ofString_pullback _ _).trans
    (congrArg ofString (ComposableArrows.ext₀ rfl)))

/-- The target of the edge of an equivalence. -/
theorem δ_zero_edgeOf (f : A ⟶ B) : (nondegenerateSpace v).X.δ 0 (edgeOf f) = vertex B :=
  (δ_eq_pullback 0 (edgeOf f)).trans ((ofString_pullback _ _).trans
    (congrArg ofString (ComposableArrows.ext₀ rfl)))

theorem π₀_mk_δ (e : (nondegenerateSpace v).X _⦋1⦌) :
    SSet.π₀.mk ((nondegenerateSpace v).X.δ 1 e) = SSet.π₀.mk ((nondegenerateSpace v).X.δ 0 e) :=
  SSet.π₀.sound (SSet.Edge.mk' e)

theorem π₀_mk_vertex (x : (nondegenerateSpace v).X _⦋0⦌) :
    SSet.π₀.mk x = SSet.π₀.mk (vertex (x.obj 0)) := by
  obtain ⟨e, h₁, h₂⟩ := exists_edge_vertex x
  exact (congrArg SSet.π₀.mk h₁).symm.trans ((π₀_mk_δ e).trans (congrArg SSet.π₀.mk h₂))

/-- The components of `BMF1C^ndeg(sVect)` are the classes under compatible equivalence. -/
theorem π₀_mk_eq_iff (x y : (nondegenerateSpace v).X _⦋0⦌) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔ Nonempty (x.obj 0 ⟶ y.obj 0) := by
  constructor
  · intro h
    replace h := (SSet.π₀.mk_eq_mk_iff x y).1 h
    induction h with
    | rel a b hab =>
      obtain ⟨e, rfl, rfl⟩ := hab
      exact ⟨NondegenerateSimplex.edge e (zero_le_one' (Fin 2))⟩
    | refl a => exact ⟨𝟙 _⟩
    | symm a b _ ih => exact nonempty_hom_symm ih
    | trans a b c _ _ h₁ h₂ => exact ⟨h₁.some ≫ h₂.some⟩
  · rintro ⟨f⟩
    have h := π₀_mk_δ (edgeOf f)
    rw [δ_one_edgeOf, δ_zero_edgeOf] at h
    rw [π₀_mk_vertex x, h, ← π₀_mk_vertex y]

/-- There are at least two components outside characteristic two, over the complex numbers too:
that of super vector spaces and that of their product with the toric code. -/
theorem exists_π₀_mk_ne (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ x y : (nondegenerateSpace k).X _⦋0⦌, SSet.π₀.mk x ≠ SSet.π₀.mk y :=
  ⟨vertex (smallSuper k), vertex (smallToric h2), fun h =>
    (isEmpty_smallSuper_smallToric h2).false ((π₀_mk_eq_iff _ _).1 h).some⟩

theorem edge_edgeOf (f : A ⟶ B) :
    NondegenerateSimplex.edge (edgeOf f) (zero_le_one' (Fin 2)) = f :=
  Hom.ext' rfl HEq.rfl (fun _ _ => HEq.rfl) fun _ => HEq.rfl

theorem isIsomorphicCompatibly_edge (x : NondegenerateSimplex v (Fin 3)) {i j l : Fin 3}
    (p : i ≤ j) (q : j ≤ l) :
    IsIsomorphicCompatibly (x.edge p ≫ x.edge q) (x.edge (p.trans q)) :=
  ⟨x.compIso p q, isMonoidal_natIso (x.comp p q), fun e =>
    (x.comp_iso p q e).trans (Hom.comp_iso (x.edge p) (x.edge q) e).symm⟩

/-- Three equivalences bound a triangle exactly when the composite of two is isomorphic to the
third, compatibly with the identifications. -/
theorem exists_triangle_iff (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) :
    (∃ x : (nondegenerateSpace v).X _⦋2⦌, (nondegenerateSpace v).X.δ 2 x = edgeOf f ∧
      (nondegenerateSpace v).X.δ 0 x = edgeOf g ∧ (nondegenerateSpace v).X.δ 1 x = edgeOf h) ↔
      IsIsomorphicCompatibly (f ≫ g) h := by
  constructor
  · rintro ⟨x, hf, hg, hh⟩
    have key : ∀ {A B C : SVectNondegenerate v} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C},
        Arrow.mk (NondegenerateSimplex.edge x (show (0 : Fin 3) ≤ 1 by decide)) = Arrow.mk f →
        Arrow.mk (NondegenerateSimplex.edge x (show (1 : Fin 3) ≤ 2 by decide)) = Arrow.mk g →
        Arrow.mk (NondegenerateSimplex.edge x (show (0 : Fin 3) ≤ 2 by decide)) = Arrow.mk h →
        IsIsomorphicCompatibly (f ≫ g) h := by
      intro A B C f g h h₁ h₂ h₃
      cases h₁
      cases h₂
      cases h₃
      exact isIsomorphicCompatibly_edge x _ _
    have e : ∀ {A B : SVectNondegenerate v} {f : A ⟶ B} {y : (nondegenerateSpace v).X _⦋1⦌},
        y = edgeOf f → Arrow.mk (NondegenerateSimplex.edge y (zero_le_one' (Fin 2))) =
          Arrow.mk f := by
      rintro A B f _ rfl
      exact congrArg Arrow.mk (edge_edgeOf f)
    exact key (e hf) (e hg) (e hh)
  · rintro ⟨θ, hm, hθ⟩
    obtain ⟨x, hf, hg, hh, -⟩ := exists_triangle f g h (isoMk θ hm) hθ
    exact ⟨x, hf, hg, hh⟩

/-- At the product with the toric code two different triangles have the same boundary: there are
natural isomorphisms that are not identities. -/
theorem exists_triangle_ne (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ x y : (nondegenerateSpace k).X _⦋2⦌,
      (∀ i, (nondegenerateSpace k).X.δ i x = (nondegenerateSpace k).X.δ i y) ∧ x ≠ y := by
  obtain ⟨θ, hm, hθ, hne⟩ := exists_cell_smallToric h2
  let A := smallToric h2
  have key : ∀ θ : 𝟭 A.carrier ≅ 𝟭 A.carrier, NatTrans.IsMonoidal θ.hom →
      (∀ e, θ.hom.app (A.embedding.obj e) = 𝟙 _) →
      ∃ x : NondegenerateSimplex k (Fin 3), (∀ i, x.pullback (face i) = edgeOf (𝟙 A)) ∧
        ∃ η : Hom.toEquivalence (𝟙 A) ≫ Hom.toEquivalence (𝟙 A) ⟶ Hom.toEquivalence (𝟙 A),
          (∀ X, (natTrans η).app X = θ.hom.app X) ∧
          HEq (x.comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)) η := by
    intro θ hm hθ
    let e : Hom.toEquivalence (𝟙 A) ≫ Hom.toEquivalence (𝟙 A) ≅ Hom.toEquivalence (𝟙 A) :=
      isoMk (Functor.leftUnitor (𝟭 A.carrier) ≪≫ θ)
        (inferInstanceAs (NatTrans.IsMonoidal ((Functor.leftUnitor (𝟭 A.carrier)).hom ≫ θ.hom)))
    have he : ∀ X, (natTrans e.hom).app X = θ.hom.app X := fun X => Category.id_comp _
    obtain ⟨x, h₁, h₂, h₃, h₄⟩ := exists_triangle (𝟙 A) (𝟙 A) (𝟙 A) e fun i => by
      refine (congrArg (· ≫ (Hom.iso (𝟙 A)).hom.app i) ((he _).trans (hθ i))).trans ?_
      exact ((Hom.comp_iso (𝟙 A) (𝟙 A) i).trans rfl).symm
    exact ⟨x, fun i => by fin_cases i; exacts [h₂, h₃, h₁], e.hom, he, h₄⟩
  obtain ⟨x, hx, η, hη, h⟩ := key θ hm hθ
  obtain ⟨y, hy, η', hη', h'⟩ := key (Iso.refl _) NatTrans.IsMonoidal.id fun _ => rfl
  refine ⟨x, y, fun i => (hx i).trans (hy i).symm, fun hxy => hne (NatTrans.ext (funext fun X => ?_))⟩
  subst hxy
  exact (hη X).symm.trans ((congrArg (fun η => (natTrans η).app X)
    (eq_of_heq (h.symm.trans h'))).trans (hη' X))

/-- Where the identification is essentially surjective a triangle is determined by its boundary:
cells respect the identifications. -/
theorem triangle_eq {x y : (nondegenerateSpace v).X _⦋2⦌}
    (h : ∀ i, (nondegenerateSpace v).X.δ i x = (nondegenerateSpace v).X.δ i y)
    (hx : (x.obj 0).embedding.EssSurj) : x = y := by
  have hf : ∀ i j : Fin 3, i ≤ j → ∃ a i' j', i' ≤ j' ∧ face a i' = i ∧ face a j' = j := by decide
  have h₀ : x.obj = y.obj := funext fun i => by
    obtain ⟨a, i, -, -, rfl, -⟩ := hf i i le_rfl
    exact congrArg (fun z : NondegenerateSimplex v (Fin 2) => z.obj i) (h a)
  have h₁ : ∀ {i j : Fin 3} (p : i ≤ j), HEq (x.hom p) (y.hom p) := fun {i j} p => by
    obtain ⟨a, i, j, p', rfl, rfl⟩ := hf i j p
    exact hom_heq_of_pullback_eq (h a) p'
  have h₂ : ∀ {i j : Fin 3} (p : i ≤ j), HEq (x.iso p) (y.iso p) := fun {i j} p => by
    obtain ⟨a, i, j, p', rfl, rfl⟩ := hf i j p
    exact iso_heq_of_pullback_eq (h a) p'
  refine triangle_ext h ?_
  clear h
  obtain ⟨X, F, a, ha, c, hc, hd⟩ := x
  obtain ⟨Y, G, b, hb, d, hc', hd'⟩ := y
  dsimp only at h₀ h₁ h₂ hx ⊢
  subst h₀
  obtain rfl : @F = @G := funext fun _ => funext fun _ => funext fun p => eq_of_heq (h₁ p)
  obtain rfl : @a = @b := funext fun _ => funext fun _ => funext fun p => eq_of_heq (h₂ p)
  let z : NondegenerateSimplex v (Fin 3) := ⟨X, F, a, ha, c, hc, hd⟩
  have p : (0 : Fin 3) ≤ 1 := by decide
  have q : (1 : Fin 3) ≤ 2 := by decide
  have hz : ∀ e, (Hom.iso (z.edge p ≫ z.edge q)).hom.app e =
      (functorOf (F q)).map ((a p).hom.app e) ≫ (a q).hom.app e :=
    Hom.comp_iso (z.edge p) (z.edge q)
  have h : natTrans (c p q) = natTrans (d p q) :=
    natTrans_eq_of_essSurj (f := z.edge p ≫ z.edge q) (g := z.edge (p.trans q))
      (fun e => (hc p q e).trans (hz e).symm) fun e => (hc' p q e).trans (hz e).symm
  exact heq_of_eq (hom_ext fun Z => NatTrans.congr_app h Z)

/-- A tetrahedron is determined by any three of its faces. -/
theorem tetrahedron_eq {x y : (nondegenerateSpace v).X _⦋3⦌} (b : Fin 4)
    (h : ∀ a, a ≠ b → (nondegenerateSpace v).X.δ a x = (nondegenerateSpace v).X.δ a y) : x = y :=
  tetrahedron_ext b h

/-- Edges between such vertices are the compatible braided equivalences. -/
theorem existsUnique_eq_edgeOf (e : (nondegenerateSpace v).X _⦋1⦌)
    (hA : (nondegenerateSpace v).X.δ 1 e = vertex A)
    (hB : (nondegenerateSpace v).X.δ 0 e = vertex B) : ∃! f : A ⟶ B, e = edgeOf f := by
  obtain rfl : e.obj 0 = A := congrArg (fun x : NondegenerateSimplex v (Fin 1) => x.obj 0) hA
  obtain rfl : e.obj 1 = B := congrArg (fun x : NondegenerateSimplex v (Fin 1) => x.obj 0) hB
  let f : e.obj 0 ⟶ e.obj 1 := NondegenerateSimplex.edge e (zero_le_one' (Fin 2))
  refine ⟨f, edge_ext (fun a => ?_) HEq.rfl HEq.rfl, fun g hg => ?_⟩
  · fin_cases a
    exacts [hB.trans (δ_zero_edgeOf f).symm, hA.trans (δ_one_edgeOf f).symm]
  · exact (eq_of_heq ((congr_arg_heq (fun x : NondegenerateSimplex v (Fin 2) =>
      x.edge (zero_le_one' (Fin 2))) hg).trans (heq_of_eq (edge_edgeOf g)))).symm

/-- Up to a unique isomorphism that respects its cell, the edge from a vertex of a simplex to
itself is the identity. -/
theorem existsUnique_unit {ι : Type} [Preorder ι] (x : NondegenerateSimplex v ι) (i : ι) :
    ∃! u : x.hom (le_refl i) ≅ 𝟙 (x.obj i).toBraidedFusionCat,
      x.comp (le_refl i) (le_refl i) = x.hom (le_refl i) ◁ u.hom ≫ (ρ_ _).hom := by
  refine ⟨x.unitIso i, x.comp_refl_right (le_refl i), fun u hu => Iso.ext ?_⟩
  exact whiskerLeft_injective _ ((cancel_mono _).1 (hu.symm.trans (x.comp_refl_right (le_refl i))))

/-- Some boundary of a tetrahedron, at the product with the toric code, is not filled. -/
theorem exists_not_boundary (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ (z : (nondegenerateSpace k).X _⦋3⦌) (t : (nondegenerateSpace k).X _⦋2⦌),
      (∀ i, (nondegenerateSpace k).X.δ i t =
        (nondegenerateSpace k).X.δ i ((nondegenerateSpace k).X.δ 3 z)) ∧
      ¬ ∃ x : (nondegenerateSpace k).X _⦋3⦌, (nondegenerateSpace k).X.δ 3 x = t ∧
        ∀ i, i ≠ 3 → (nondegenerateSpace k).X.δ i x = (nondegenerateSpace k).X.δ i z := by
  obtain ⟨s, t, hb, hne⟩ := exists_triangle_ne k h2
  have hs : (nondegenerateSpace k).X.δ 3 ((nondegenerateSpace k).X.σ 2 s) = s :=
    ConcreteCategory.congr_hom ((nondegenerateSpace k).X.δ_comp_σ_succ (i := (2 : Fin 3))) s
  refine ⟨(nondegenerateSpace k).X.σ 2 s, t, fun i => ?_, ?_⟩
  · rw [hs, hb]
  · rintro ⟨x, hx, h⟩
    refine hne ?_
    rw [← hs, ← hx]
    exact congrArg _ (tetrahedron_eq 3 h).symm

/-- The non-trivial element of `Bℤ/2` carries the constant edge to the twist by the parity. -/
theorem smul_edgeOf_id (A : SVectNondegenerate v) (z : Parity.{u + 1}) (hz : z ≠ 1) :
    HigherCat.smulApp BZTwo.X (nondegenerateSpace v).X
      (show BZTwo.{u + 1}.X _⦋1⦌ from ComposableArrows.mk₁
        (show SingleObj.star Parity.{u + 1} ⟶ SingleObj.star Parity.{u + 1} from z))
      (edgeOf (𝟙 A)) = edgeOf (twist A) := by
  refine (ofString_smul _ (ComposableArrows.mk₁ (𝟙 A))).symm.trans ?_
  refine congrArg ofString (ComposableArrows.ext₁ rfl rfl ?_)
  exact ((Category.id_comp _).trans (if_neg hz)).trans
    (show (twist A : A ⟶ A) = 𝟙 A ≫ twist A ≫ 𝟙 A by rw [Category.id_comp, Category.comp_id])

theorem smul_edgeOf_id_ne (h2 : (2 : v) ≠ 0) (A : SVectNondegenerate v) (z : Parity.{u + 1})
    (hz : z ≠ 1) :
    HigherCat.smulApp BZTwo.X (nondegenerateSpace v).X
      (show BZTwo.{u + 1}.X _⦋1⦌ from ComposableArrows.mk₁
        (show SingleObj.star Parity.{u + 1} ⟶ SingleObj.star Parity.{u + 1} from z))
      (edgeOf (𝟙 A)) ≠ edgeOf (𝟙 A) := by
  rw [smul_edgeOf_id A z hz]
  intro h
  refine twist_ne_id h2 A (eq_of_heq ?_)
  exact (heq_of_eq (edge_edgeOf (twist A)).symm).trans ((congr_arg_heq
    (fun x : NondegenerateSimplex v (Fin 2) => x.edge (zero_le_one' (Fin 2))) h).trans
      (heq_of_eq (edge_edgeOf (𝟙 A))))

/-- In characteristic two the action is trivial. -/
theorem smul_eq_self (h2 : (2 : v) = 0) {n : SimplexCategoryᵒᵖ} (z : BZTwo.{u + 1}.X.obj n)
    (x : (nondegenerateSpace v).X.obj n) :
    HigherCat.smulApp BZTwo.X (nondegenerateSpace v).X z x = x := by
  have hp : ∀ (z : Parity.{u + 1}) (e : (SuperVec v).1), (parityPow v z).hom.app e = 𝟙 e := by
    intro z e
    unfold parityPow
    split
    · rfl
    · change VecG.mono (Equiv.refl e.ι) (VecG.Obj.DegPreserving.refl e)
        (fun i => paritySign v (e.deg i)) = 𝟙 e
      exact (VecG.mono_congr (fun _ => rfl) fun i => paritySign_eq_one h2 _).trans
        (VecG.id_eq_mono e).symm
  refine NondegenerateSimplex.ext' rfl (fun _ => HEq.rfl) (fun {i j} p => heq_of_eq ?_)
    fun _ _ => HEq.rfl
  refine Iso.ext (NatTrans.ext (funext fun e => ?_))
  refine (congrArg (_ ≫ ·) ((parityIso_app _ _ e).trans ((congrArg _ (hp _ e)).trans
    (CategoryTheory.Functor.map_id _ e)))).trans (Category.comp_id _)

/-- The nerve of the category of compatible equivalences has the same components. -/
theorem bijective_mapπ₀_ofStrings :
    Function.Bijective (SSet.mapπ₀ (ofStrings v).hom) := by
  refine ⟨fun x y h => ?_, fun x => ?_⟩
  · induction x with | mk x
    induction y with | mk y
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    exact (SVectNondegenerateSanity.π₀_mk_eq_iff x y).2 ((π₀_mk_eq_iff _ _).1 h)
  · induction x with | mk x
    exact ⟨SSet.π₀.mk (ComposableArrows.mk₀ (x.obj 0)), (π₀_mk_vertex x).symm⟩

variable (v) in
/-- The nerve of the category of compatible equivalences has the same homotopy type: a natural
isomorphism is a path of equivalences. -/
theorem isEquivariantWeakEquivalence_ofStrings :
    HigherCat.IsEquivariantWeakEquivalence (ofStrings v) :=
  FurtherProofs.MultifusionClassification.isWeakEquivalence_ofStrings_nondegenerateSpace v

end HigherFusion.NondegenerateSpaceSanity

end
