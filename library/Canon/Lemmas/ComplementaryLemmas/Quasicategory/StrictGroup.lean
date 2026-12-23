import Canon.Lemmas.ComplementaryLemmas.Quasicategory.HomotopyType
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveProduct
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Constant families of strict commutative groups

A functor `G` from finite based sets to Kan complexes that is a commutative group object of the
∞-category of spaces gives constant families of such objects. This file computes their values and
transition maps, and the sum of two families of points of `G⟨1⟩`.

## Main definitions and results

* `ComplementaryLemmas.groupVertex`: a commutative group object, as a vertex.
* `ComplementaryLemmas.segalDiagram_const`: the values of a constant family.
* `ComplementaryLemmas.exists_transition_const`: its transition maps are equivalences.
* `ComplementaryLemmas.comp_fold_strictUnderlying`: sums of families of points.
* `ComplementaryLemmas.homMk_comp_strictUnderlying`: transition maps of underlying spaces.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace ComplementaryLemmas

theorem homOfVertex_diagramVertex {K X : SSet.{u}} (p : K ⟶ X) :
    homOfVertex (diagramVertex p) = p := by
  rw [homOfVertex, diagramVertex, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- A commutative group object, as a vertex of the simplicial set of commutative group objects. -/
def groupVertex {X : SSet.{u}} (M : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ X)
    (hM : IsSegalCommGroup M) : (commGroupObjects X : SSet.{u}) _⦋0⦌ :=
  ⟨diagramVertex M, fun f => by
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, CategoryTheory.Functor.map_id_apply, homOfVertex_diagramVertex]⟩

section

variable {X D : SSet.{u}} {M : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ X} (hM : IsSegalCommGroup M)

/-- The values of a constant family of commutative group objects. -/
theorem homOfVertex_const_groupVertex (x : D _⦋0⦌) :
    homOfVertex ((SSet.const (groupVertex M hM) : D ⟶ _).app _ x).1 = M := by
  rw [SSet.const_app_vertex]
  exact homOfVertex_diagramVertex M

end

section Strict

variable {G : FinBasedSet.Skel ⥤ kanComplexNerve.KanCat.{w}}

/-- The Segal diagram of a constant family of strict commutative groups of Kan complexes. -/
theorem segalDiagram_const (hG : IsSegalCommGroup (segalNerve G ≫ CoherentNerve.ofNerve _))
    {D : SSet.{w + 1}} (x : D _⦋0⦌) :
    segalDiagram (homOfVertex ((SSet.const (groupVertex _ hG) : D ⟶ _).app _ x).1) =
      G ⋙ homotopyType :=
  (congrArg segalDiagram (homOfVertex_const_groupVertex hG x)).trans
    (segalDiagram_segalNerve_comp.{w, w + 1} G _)

theorem eqToHom_comp_eqToIso_app {C E : Type*} [Category* C] [Category* E] {F F' H : C ⥤ E}
    (h : F = H) (h' : F' = H) {n : C} {g : F.obj n ⟶ F'.obj n} {k : F.obj n = F'.obj n}
    (hg : g = eqToHom k) : g ≫ (eqToIso h').hom.app n = (eqToIso h).hom.app n := by
  subst h h' hg
  exact Category.id_comp _

/-- The class of a degenerate edge is an identity. -/
theorem exists_homMk_eq_eqToHom {S : SSet.{u}} {a b : S _⦋0⦌} (g : Edge a b) (c : S _⦋0⦌)
    (h : g.edge = S.σ 0 c) :
    ∃ hab : Truncated.HomotopyCategory.mk (V := (truncation 2).obj S) a =
      Truncated.HomotopyCategory.mk b,
      Truncated.HomotopyCategory.homMk g.toTruncated = eqToHom hab := by
  obtain rfl : c = a := (Edge.id c).src_eq.symm.trans ((congrArg (S.δ 1) h).symm.trans g.src_eq)
  obtain rfl : c = b := (Edge.id c).tgt_eq.symm.trans ((congrArg (S.δ 0) h).symm.trans g.tgt_eq)
  obtain rfl : g = Edge.id c := Edge.ext h
  exact ⟨rfl, Truncated.HomotopyCategory.homMk_id _⟩

/-- A degenerate edge between the values of two functors with equal Segal diagrams. -/
theorem homMk_comp_eqToIso_app {X : SSet.{u}} {M M' : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ X}
    {H : FinBasedSet.Skel ⥤ hoFunctor.obj X} (h : segalDiagram M = H) (h' : segalDiagram M' = H)
    (g : Edge (segalUnderlying M) (segalUnderlying M')) (c : X _⦋0⦌) (hg : g.edge = X.σ 0 c) :
    Truncated.HomotopyCategory.homMk g.toTruncated ≫ (eqToIso h').hom.app _ =
      (eqToIso h).hom.app (show FinBasedSet.Skel from (1 : ℕ)) :=
  (exists_homMk_eq_eqToHom g c hg).elim fun _ k => eqToHom_comp_eqToIso_app h h' k

/-- The edges of a constant map are degenerate. -/
theorem const_comp_app_one {D X Y : SSet.{u}} (v : X _⦋0⦌) (p : X ⟶ Y) (e : D _⦋1⦌) :
    ((SSet.const v : D ⟶ X) ≫ p).app _ e = Y.σ 0 (p.app _ v) := by
  rw [const_comp]
  change Y.map _ _ = _
  rw [show (⦋1⦌ : SimplexCategory).const ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
  rfl

/-- The transition map between two members of a constant family of commutative group objects is an
equivalence. -/
theorem exists_transition_const {X D : SSet.{u}} (v : (commGroupObjects X : SSet.{u}) _⦋0⦌)
    (x y : D _⦋0⦌) (e : D _⦋1⦌) :
    ∃ g : Edge (segalUnderlying (homOfVertex ((SSet.const v : D ⟶ _).app _ x).1))
        (segalUnderlying (homOfVertex ((SSet.const v : D ⟶ _).app _ y).1)),
      g.edge = ((SSet.const v : D ⟶ _) ≫ (commGroupObjects _).ι ≫ evalAt _
        (nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))))).app _ e ∧
      IsIso (Truncated.HomotopyCategory.homMk g.toTruncated) := by
  rw [const_comp_app_one]
  have key {v' v'' : (commGroupObjects X : SSet.{u}) _⦋0⦌} (h' : v' = v) (h'' : v'' = v)
      (c : X _⦋0⦌) (hc : c = segalUnderlying (homOfVertex v.1)) :
      ∃ g : Edge (segalUnderlying (homOfVertex v'.1)) (segalUnderlying (homOfVertex v''.1)),
        g.edge = X.σ 0 c ∧ IsIso (Truncated.HomotopyCategory.homMk g.toTruncated) := by
    subst h' h'' hc
    exact ⟨Edge.id _, rfl, isIso_homMk_of_invStruct (Edge.InvStruct.invStructId _)⟩
  exact key (const_app_vertex _ _) (const_app_vertex _ _) _ (evalAt_app_eq_homOfVertex_app _ _)

/-- Equal maps are homotopic. -/
theorem nonempty_homotopy_of_eq {X Y : SSet.{w}} {f g : X ⟶ Y} (h : f = g) :
    Nonempty (SSet.Homotopy f g) :=
  h ▸ ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

/-- Pairs of homotopic maps are homotopic. -/
theorem nonempty_homotopy_lift {T K L : SSet.{w}} {a a' : T ⟶ K} {b b' : T ⟶ L}
    (h : Nonempty (SSet.Homotopy a a')) (h' : Nonempty (SSet.Homotopy b b')) :
    Nonempty (SSet.Homotopy (lift a b) (lift a' b')) := by
  obtain ⟨H⟩ := h
  obtain ⟨H'⟩ := h'
  exact ⟨{
    h := lift H.h H'.h
    h₀ := (comp_lift _ _ _).trans (congrArg₂ lift H.h₀ H'.h₀)
    h₁ := (comp_lift _ _ _).trans (congrArg₂ lift H.h₁ H'.h₁)
    rel := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim) }⟩

variable {D : FinBasedSet.Skel ⥤ hoFunctor.obj kanComplexNerve.{w}} (φ : D ≅ G ⋙ homotopyType)
  {L : kanComplexNerve.KanCat.{w}} {E : G.obj (show FinBasedSet.Skel from (1 : ℕ)) ⟶ L}

/-- In a strict commutative group `G` of Kan complexes with a map `E` from `G⟨1⟩` to a Kan complex
`L` that takes sums to values of an operation `t` up to homotopy, the sum of two families of points
is the family of their values under `t`. -/
theorem comp_fold_eq_of_strict {t : L.obj ⊗ L.obj ⟶ L.obj}
    (ht : Nonempty (SSet.Homotopy (G.map (FinBasedSet.fold 2) ≫ E).hom
      (lift (G.map (FinBasedSet.rho 2 0) ≫ E).hom (G.map (FinBasedSet.rho 2 1) ≫ E).hom ≫ t)))
    {T : kanComplexNerve.KanCat.{w}} {a b : T.obj ⟶ L.obj}
    {m : homotopyType.obj T ⟶ D.obj (show FinBasedSet.Skel from (2 : ℕ))}
    (ha : m ≫ D.map (FinBasedSet.rho 2 0) ≫ φ.hom.app _ ≫ homotopyType.map E =
      homotopyType.map (ObjectProperty.homMk a))
    (hb : m ≫ D.map (FinBasedSet.rho 2 1) ≫ φ.hom.app _ ≫ homotopyType.map E =
      homotopyType.map (ObjectProperty.homMk b)) :
    m ≫ D.map (FinBasedSet.fold 2) ≫ φ.hom.app _ ≫ homotopyType.map E =
      homotopyType.map (ObjectProperty.homMk (lift a b ≫ t)) := by
  obtain ⟨μ, hμ⟩ := exists_homotopyType_map_eq (m ≫ φ.hom.app _)
  have key (f : (show FinBasedSet.Skel from (2 : ℕ)) ⟶ (show FinBasedSet.Skel from (1 : ℕ))) :
      m ≫ D.map f ≫ φ.hom.app _ ≫ homotopyType.map E = homotopyType.map (μ ≫ G.map f ≫ E) := by
    rw [Functor.map_comp, Functor.map_comp, hμ, Category.assoc, φ.hom.naturality_assoc]
    rfl
  have : L.obj.KanComplex := L.property
  rw [key, homotopyType_map_eq_iff] at ha hb ⊢
  refine KanHomotopy.homotopy_trans (ht.map fun H => KanHomotopy.homotopyPrecomp μ.hom H) ?_
  rw [← Category.assoc, comp_lift]
  exact (nonempty_homotopy_lift ha hb).map fun H => InfinityCat.homotopyComp H t

/-- The underlying space of a diagram that is isomorphic to a strict commutative group `G` of Kan
complexes is every Kan complex isomorphic to `G⟨1⟩`. -/
def strictUnderlying (e : G.obj (show FinBasedSet.Skel from (1 : ℕ)) ≅ L) :
    D.obj (show FinBasedSet.Skel from (1 : ℕ)) ≅ homotopyType.obj L :=
  φ.app _ ≪≫ homotopyType.mapIso e

/-- Sums in a diagram that is isomorphic to a strict commutative group. -/
theorem comp_fold_strictUnderlying (e : G.obj (show FinBasedSet.Skel from (1 : ℕ)) ≅ L)
    {t : L.obj ⊗ L.obj ⟶ L.obj}
    (ht : Nonempty (SSet.Homotopy (G.map (FinBasedSet.fold 2) ≫ e.hom).hom
      (lift (G.map (FinBasedSet.rho 2 0) ≫ e.hom).hom
        (G.map (FinBasedSet.rho 2 1) ≫ e.hom).hom ≫ t)))
    {T : kanComplexNerve.KanCat.{w}} {a b : T.obj ⟶ L.obj}
    {m : homotopyType.obj T ⟶ D.obj (show FinBasedSet.Skel from (2 : ℕ))}
    (ha : m ≫ D.map (FinBasedSet.rho 2 0) ≫ (strictUnderlying φ e).hom =
      homotopyType.map (ObjectProperty.homMk a))
    (hb : m ≫ D.map (FinBasedSet.rho 2 1) ≫ (strictUnderlying φ e).hom =
      homotopyType.map (ObjectProperty.homMk b)) :
    m ≫ D.map (FinBasedSet.fold 2) ≫ (strictUnderlying φ e).hom =
      homotopyType.map (ObjectProperty.homMk (lift a b ≫ t)) :=
  comp_fold_eq_of_strict φ ht ha hb

/-- Maps of underlying spaces. -/
theorem comp_strictUnderlying {D' : FinBasedSet.Skel ⥤ hoFunctor.obj kanComplexNerve.{w}}
    (φ' : D' ≅ G ⋙ homotopyType) {L' : kanComplexNerve.KanCat.{w}}
    (e : G.obj (show FinBasedSet.Skel from (1 : ℕ)) ≅ L)
    (e' : G.obj (show FinBasedSet.Skel from (1 : ℕ)) ≅ L') {p : L ⟶ L'} (hp : e.hom ≫ p = e'.hom)
    {g : D.obj (show FinBasedSet.Skel from (1 : ℕ)) ⟶ D'.obj (show FinBasedSet.Skel from (1 : ℕ))}
    (hg : g ≫ φ'.hom.app _ = φ.hom.app _) :
    g ≫ (strictUnderlying φ' e').hom = (strictUnderlying φ e).hom ≫ homotopyType.map p := by
  change g ≫ φ'.hom.app _ ≫ homotopyType.map e'.hom =
    (φ.hom.app _ ≫ homotopyType.map e.hom) ≫ homotopyType.map p
  rw [← Category.assoc, hg, Category.assoc, ← Functor.map_comp, hp]

/-- Degenerate edges between functors with the diagram of one strict commutative group are maps of
their underlying spaces. -/
theorem homMk_comp_strictUnderlying
    {M M' : nerve (AsSmall.{w + 1} FinBasedSet.Skel) ⟶ kanComplexNerve.{w}}
    (h : segalDiagram M = G ⋙ homotopyType) (h' : segalDiagram M' = G ⋙ homotopyType)
    (g : Edge (segalUnderlying M) (segalUnderlying M')) (c : kanComplexNerve.{w} _⦋0⦌)
    (hg : g.edge = kanComplexNerve.{w}.σ 0 c) {L' : kanComplexNerve.KanCat.{w}}
    (e : G.obj (show FinBasedSet.Skel from (1 : ℕ)) ≅ L)
    (e' : G.obj (show FinBasedSet.Skel from (1 : ℕ)) ≅ L') {p : L ⟶ L'} (hp : e.hom ≫ p = e'.hom) :
    Truncated.HomotopyCategory.homMk g.toTruncated ≫ (strictUnderlying (eqToIso h') e').hom =
      (strictUnderlying (eqToIso h) e).hom ≫ homotopyType.map p :=
  comp_strictUnderlying (eqToIso h) (eqToIso h') e e' hp (homMk_comp_eqToIso_app h h' g c hg)

end Strict

end ComplementaryLemmas

end
