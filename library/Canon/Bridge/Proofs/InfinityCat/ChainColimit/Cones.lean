import Canon.Bridge.Proofs.InfinityCat.ChainColimit.LeftExtended
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitTriangle
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# Cones of diagrams indexed by a preordered set

For a map out of the nerve of a preordered set, a functor into the set bounded by an element gives
a cone ending at the value there. When two such cones over one functor are colimits, the value at
the inequality of their ends is invertible. When the cone at each member of a part over the objects
below it is a colimit, the colimits over the part and over the objects are the same.

## Main definitions and results

* `Canon.coneCylinder`
* `Canon.isEquivalenceEdge_of_isColimitCylinder_coneCylinder`
* `Canon.isColimitCylinder_coneCylinder_iff_of_forall_below`
* `Canon.isColimitCylinder_coneCylinder_iff_of_le`
* `Canon.isEquivalenceEdge_edgeAt_of_forall_le`
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

variable {Y : SSet.{u}} {L : Type} [Preorder L] {K : Type} [SmallCategory K]

/-- The prism on a bounded functor into a preordered set, constant at the bound at the end. -/
def coneFunctor (j : K ⥤ L) {d : L} (h : ∀ s, j.obj s ≤ d) : Fin 2 × K ⥤ L :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    ({ app := fun s ↦ homOfLE (h s)
       naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } : j ⟶ (Functor.const K).obj d))

/-- The cone of a map out of a preordered set over a bounded functor, ending at the value at the
bound. -/
def coneCylinder (G : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ Y) (j : K ⥤ L) {d : L}
    (h : ∀ s, j.obj s ≤ d) : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1] ⟶ Y :=
  nerveCylinder K ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (coneFunctor j h)) ≫ G

/-- The value of a map at an element. -/
abbrev valueAt (G : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ Y) (d : L) : Y _⦋0⦌ :=
  G.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ d⟩

variable (G : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ Y)

/-- Functors into a preordered set with the same objects are equal. -/
theorem functor_ext_thin {C : Type} [Category C] {F F' : C ⥤ L} (h : ∀ c, F.obj c = F'.obj c) :
    F = F' :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

/-- The objects of a prism. -/
theorem coneFunctor_obj (j : K ⥤ L) {d : L} (h : ∀ s, j.obj s ≤ d) (i : Fin 2)
    (s : K) : (coneFunctor j h).obj (i, s) = ![j.obj s, d] i := by
  fin_cases i <;> rfl

/-- A cone starts at the diagram of its functor. -/
theorem ι₀_coneCylinder (j : K ⥤ L) {d : L} (h : ∀ s, j.obj s ≤ d) :
    SSet.ι₀ ≫ coneCylinder G j h = SSet.uliftFunctor.{u, 0}.map (nerveMap j) ≫ G := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x⟩ ↦ ?_
  refine congrArg (G.app m) (ULift.ext _ _ ?_)
  exact functor_ext_thin fun _ ↦ rfl

/-- A cone ends at the value at its bound. -/
theorem ι₁_coneCylinder (j : K ⥤ L) {d : L} (h : ∀ s, j.obj s ≤ d) :
    SSet.ι₁ ≫ coneCylinder G j h = SSet.const (valueAt G d) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x⟩ ↦ ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply G (SimplexCategory.const m.unop ⦋0⦌ 0).op _)
  refine congrArg (G.app m) (ULift.ext _ _ ?_)
  exact functor_ext_thin fun _ ↦ rfl

/-- Restricting a cone restricts its functor. -/
theorem coneCylinder_precomp {K' : Type} [SmallCategory K'] (Φ : K' ⥤ K) (j : K ⥤ L) {d : L}
    (h : ∀ s, j.obj s ≤ d) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap Φ) ▷ Δ[1] ≫ coneCylinder G j h =
      coneCylinder G (Φ ⋙ j) fun s ↦ h (Φ.obj s) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ ↦ ?_
  refine congrArg (G.app m) (ULift.ext _ _ (functor_ext_thin fun c ↦ ?_))
  exact (coneFunctor_obj j h _ _).trans
    (coneFunctor_obj (Φ ⋙ j) (fun s ↦ h (Φ.obj s)) _ (x.obj c)).symm

/-- A cone of a restricted map is the cone of the map over the composite functor. -/
theorem coneCylinder_map {L' : Type} [Preorder L'] (F : L' →o L) (j : K ⥤ L') {d : L'}
    (h : ∀ s, j.obj s ≤ d) :
    coneCylinder (SSet.uliftFunctor.{u, 0}.map (nerveMap F.monotone.functor) ≫ G) j h =
      coneCylinder G (j ⋙ F.monotone.functor) fun s ↦ F.monotone (h s) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ ↦ ?_
  refine congrArg (G.app m) (ULift.ext _ _ (functor_ext_thin fun c ↦ ?_))
  show F ((coneFunctor j h).obj ((SSet.stdSimplex.objEquiv t).toOrderHom c, x.obj c)) =
    (coneFunctor (j ⋙ F.monotone.functor) fun s ↦ F.monotone (h s)).obj
      ((SSet.stdSimplex.objEquiv t).toOrderHom c, x.obj c)
  refine ((congrArg F (coneFunctor_obj j h _ _)).trans ?_).trans
    (coneFunctor_obj (j ⋙ F.monotone.functor) (fun s ↦ F.monotone (h s)) _ (x.obj c)).symm
  generalize (SSet.stdSimplex.objEquiv t).toOrderHom c = b
  fin_cases b <;> rfl

variable [SSet.Quasicategory Y]

/-- The value at an inequality is invertible when the cones at its two ends over one functor are
colimits. -/
theorem isEquivalenceEdge_of_isColimitCylinder_coneCylinder (j : K ⥤ L) {a b : L} (hab : a ≤ b)
    (h : ∀ s, j.obj s ≤ a)
    (ha : SSet.IsColimitCylinder (coneCylinder G j h) (valueAt G a))
    (hb : SSet.IsColimitCylinder (coneCylinder G j fun s ↦ (h s).trans hab) (valueAt G b)) :
    SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (G.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ (homOfLE hab)⟩)) := by
  let F : Fin 3 × K ⥤ L :=
    { obj p := ![j.obj p.2, a, b] p.1
      map {p q} f := homOfLE (by
        obtain ⟨i, s⟩ := p
        obtain ⟨i', s'⟩ := q
        have hi : i ≤ i' := leOfHom f.1
        have hs : j.obj s ≤ j.obj s' := leOfHom (j.map f.2)
        fin_cases i <;> fin_cases i' <;>
          simp_all [Matrix.cons_val, (h s).trans hab]) }
  let T : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[2] ⟶ Y :=
    { app m := ↾fun p ↦ G.app m ⟨Functor.prod'
        (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.2)).toFunctor p.1.down ⋙ F⟩
      naturality m m' φ := ConcreteCategory.hom_ext _ _ fun p ↦
        Eq.trans (congrArg (G.app m') (ULift.ext _ _ (functor_ext_thin fun _ ↦ rfl)))
          (NatTrans.naturality_apply G φ (⟨Functor.prod'
            (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.2)).toFunctor p.1.down ⋙ F⟩ :
              (SSet.uliftFunctor.{u, 0}.obj (nerve L)).obj m)) }
  let e : SSet.Edge (valueAt G a) (valueAt G b) :=
    SSet.Edge.mk (G.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ (homOfLE hab)⟩)
      ((SSet.δ_naturality_apply G 1 _).symm.trans
        (congrArg (G.app _) (ULift.ext _ _ (functor_ext_thin fun i ↦ by fin_cases i; rfl))))
      ((SSet.δ_naturality_apply G 0 _).symm.trans
        (congrArg (G.app _) (ULift.ext _ _ (functor_ext_thin fun i ↦ by fin_cases i; rfl))))
  refine SSet.isEquivalenceEdge_of_edge_eq (e := e) rfl
    (SSet.IsColimitCylinder.isEquivalenceEdge_of_triangle T e ?_ ?_ ?_)
  · convert ha using 1
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ ↦ ?_
    refine congrArg (G.app m) (ULift.ext _ _ (functor_ext_thin fun c ↦ ?_))
    show ![j.obj (x.obj c), a, b] ((SimplexCategory.δ (2 : Fin 3)).toOrderHom
      ((SSet.stdSimplex.objEquiv t).toOrderHom c)) = ((coneFunctor j h).obj
        ((SSet.stdSimplex.objEquiv t).toOrderHom c, x.obj c))
    generalize (SSet.stdSimplex.objEquiv t).toOrderHom c = b'
    fin_cases b' <;> rfl
  · convert hb using 1
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ ↦ ?_
    refine congrArg (G.app m) (ULift.ext _ _ (functor_ext_thin fun c ↦ ?_))
    show ![j.obj (x.obj c), a, b] ((SimplexCategory.δ (1 : Fin 3)).toOrderHom
      ((SSet.stdSimplex.objEquiv t).toOrderHom c)) =
        ((coneFunctor j fun s ↦ (h s).trans hab).obj
          ((SSet.stdSimplex.objEquiv t).toOrderHom c, x.obj c))
    generalize (SSet.stdSimplex.objEquiv t).toOrderHom c = b'
    fin_cases b' <;> rfl
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ ↦ ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply G (SSet.stdSimplex.objEquiv t).op _)
    refine congrArg (G.app m) (ULift.ext _ _ (functor_ext_thin fun c ↦ ?_))
    show ![j.obj (x.obj c), a, b] ((SimplexCategory.δ (0 : Fin 3)).toOrderHom
      ((SSet.stdSimplex.objEquiv t).toOrderHom c)) = (ComposableArrows.mk₁ (homOfLE hab)).obj
        ((SSet.stdSimplex.objEquiv t).toOrderHom c)
    generalize (SSet.stdSimplex.objEquiv t).toOrderHom c = b'
    fin_cases b' <;> rfl

omit [SSet.Quasicategory Y] in
/-- The cone over a comma category of an inclusion is that over its projection. -/
theorem commaCylinder_eq_coneCylinder {L₀ : Type} [SmallCategory L₀] (ι : L₀ ⥤ L) (d : L) :
    nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (NerveSection.commaProj ι d)) ≫ G =
      coneCylinder G (CostructuredArrow.proj ι d ⋙ ι) fun x ↦ leOfHom x.hom := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ ↦ ?_
  exact congrArg (G.app m) (ULift.ext _ _ (functor_ext_thin fun _ ↦ rfl))

/-- Restriction of cones along an equivalence keeps colimits. -/
theorem isColimitCylinder_coneCylinder_equivalence {K' : Type} [SmallCategory K'] (Φ : K' ⥤ K)
    [Φ.IsEquivalence] (j : K ⥤ L) {d : L} (h : ∀ s, j.obj s ≤ d) :
    SSet.IsColimitCylinder (coneCylinder G (Φ ⋙ j) fun s ↦ h (Φ.obj s)) (valueAt G d) ↔
      SSet.IsColimitCylinder (coneCylinder G j h) (valueAt G d) := by
  rw [← coneCylinder_precomp G Φ j h]
  exact SSet.IsColimitCylinder.precomp_iff (ι₁_coneCylinder G j h) _ fun H H' e ↦
    SSet.coconeSpace_o.isColimitCocone_reindex_final Φ
      (isWeakEquivalence_nerve_structuredArrow_of_isEquivalence Φ) H H' e

/-- When the cone at each member of a part over the objects below it is a colimit, and the
objects lie in the part, the colimits over the part and over the objects are the same. -/
theorem isColimitCylinder_coneCylinder_iff_of_forall_below [Quiver.IsThin K] (j : K ⥤ L)
    [j.Full] {p : L → Prop} (hK : ∀ s, p (j.obj s)) {d : L} (hd : ∀ x, p x → x ≤ d)
    (hext : ∀ x, p x → SSet.IsColimitCylinder
      (coneCylinder G (ObjectProperty.ι (fun s ↦ j.obj s ≤ x) ⋙ j) fun s ↦ s.property)
      (valueAt G x)) :
    SSet.IsColimitCylinder (coneCylinder G j fun s ↦ hd _ (hK s)) (valueAt G d) ↔
      SSet.IsColimitCylinder (coneCylinder G (Subtype.mono_coe p).functor fun x ↦ hd _ x.2)
        (valueAt G d) := by
  let L₀ := { x : Subtype p // ∃ s, j.obj s = x.1 }
  let incl : L₀ ⥤ Subtype p := (Subtype.mono_coe _).functor
  have : incl.Full := ⟨fun {x y} f ↦ ⟨homOfLE (leOfHom f :), Subsingleton.elim _ _⟩⟩
  have : incl.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have hincl : Function.Injective incl.obj := fun _ _ e ↦ Subtype.ext e
  let Φ : K ⥤ L₀ :=
    { obj s := ⟨⟨j.obj s, hK s⟩, s, rfl⟩
      map f := homOfLE (leOfHom (j.map f) :) }
  have : Φ.Full := ⟨fun {s t} f ↦ ⟨j.preimage (homOfLE (leOfHom f :)), Subsingleton.elim _ _⟩⟩
  have : Φ.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have : Φ.EssSurj := ⟨fun ⟨⟨x, hx⟩, s, hs⟩ ↦ ⟨s, ⟨eqToIso (Subtype.ext (Subtype.ext hs))⟩⟩⟩
  have : Φ.IsEquivalence := { }
  let ιL := (Subtype.mono_coe p).functor
  let k := coneCylinder G ιL fun x ↦ hd _ x.2
  have hk₁ : SSet.ι₁ ≫ k = SSet.const (valueAt G d) := ι₁_coneCylinder G _ _
  have hLE : NerveSection.IsLeftExtendedMap incl (SSet.ι₀ ≫ k) := by
    intro x
    rw [ι₀_coneCylinder, commaCylinder_eq_coneCylinder]
    let G' := SSet.uliftFunctor.{u, 0}.map (nerveMap ιL) ≫ G
    let Ψ : ObjectProperty.FullSubcategory (fun s ↦ j.obj s ≤ x.1) ⥤ CostructuredArrow incl x :=
      { obj s := CostructuredArrow.mk (Y := Φ.obj s.obj) (homOfLE s.property)
        map f := CostructuredArrow.homMk (Φ.map f.hom) (Subsingleton.elim _ _) }
    have : Ψ.Full := ⟨fun {s t} f ↦
      ⟨ObjectProperty.homMk (Φ.preimage f.left),
        CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩⟩
    have : Ψ.Faithful := ⟨fun _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩
    have : Ψ.EssSurj := ⟨fun y ↦ by
      obtain ⟨s, hs⟩ := y.left.2
      have e : Φ.obj s = y.left := Subtype.ext (Subtype.ext hs)
      refine ⟨⟨s, hs.trans_le (leOfHom y.hom)⟩, ⟨CostructuredArrow.isoMk (eqToIso e) ?_⟩⟩
      exact Subsingleton.elim _ _⟩
    have : Ψ.IsEquivalence := { }
    refine (isColimitCylinder_coneCylinder_equivalence G' Ψ _ _).1 ?_
    rw [coneCylinder_map G ⟨Subtype.val, Subtype.mono_coe p⟩]
    exact hext x.1 x.2
  refine Iff.trans ?_
    (NerveSection.isColimitCylinder_precomp_iff_of_isLeftExtendedMap incl hincl hk₁ hLE)
  have e : SSet.uliftFunctor.{u, 0}.map (nerveMap incl) ▷ Δ[1] ≫ k =
      coneCylinder G (incl ⋙ ιL) fun x ↦ hd _ x.1.2 :=
    coneCylinder_precomp G incl ιL fun x ↦ hd _ x.2
  rw [e, ← isColimitCylinder_coneCylinder_equivalence G Φ]
  exact Iff.rfl

/-- The value of a map at an inequality. -/
abbrev edgeAt {a b : L} (h : a ≤ b) : Y _⦋1⦌ :=
  G.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ (homOfLE h)⟩

/-- A composite of an equivalence after an inequality is one exactly when the inequality is. -/
theorem isEquivalenceEdge_edgeAt_iff_trans {a b c : L} (h : a ≤ b) (h' : b ≤ c)
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (edgeAt G h'))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (edgeAt G h)) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (edgeAt G (h.trans h'))) := by
  let t : Y _⦋2⦌ := G.app (op ⦋2⦌) ⟨ComposableArrows.mk₂ (homOfLE h) (homOfLE h')⟩
  have face : ∀ (i : Fin 3) {p q : L} (hpq : p ≤ q),
      (∀ k, (ComposableArrows.mk₂ (homOfLE h) (homOfLE h')).obj (i.succAbove k) = ![p, q] k) →
      Y.δ i t = edgeAt G hpq := fun i p q hpq hk ↦ by
    refine (SSet.δ_naturality_apply G i _).symm.trans
      (congrArg (G.app _) (ULift.ext _ _ (functor_ext_thin fun k ↦ ?_)))
    refine (hk k).trans ?_
    fin_cases k <;> rfl
  have e₀ := face 0 h' fun k ↦ by fin_cases k <;> rfl
  have e₁ := face 1 (h.trans h') fun k ↦ by fin_cases k <;> rfl
  have e₂ := face 2 h fun k ↦ by fin_cases k <;> rfl
  have key := Canon.isEquivalenceEdge_triangle t (by rwa [e₀])
  rwa [e₂, e₁] at key

/-- A composite of an inequality after an equivalence is one exactly when the inequality is. -/
theorem isEquivalenceEdge_edgeAt_iff_trans_left {a b c : L} (h : a ≤ b) (h' : b ≤ c)
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (edgeAt G h))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (edgeAt G h')) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (edgeAt G (h.trans h'))) := by
  let t : Y _⦋2⦌ := G.app (op ⦋2⦌) ⟨ComposableArrows.mk₂ (homOfLE h) (homOfLE h')⟩
  have face : ∀ (i : Fin 3) {p q : L} (hpq : p ≤ q),
      (∀ k, (ComposableArrows.mk₂ (homOfLE h) (homOfLE h')).obj (i.succAbove k) = ![p, q] k) →
      Y.δ i t = edgeAt G hpq := fun i p q hpq hk ↦ by
    refine (SSet.δ_naturality_apply G i _).symm.trans
      (congrArg (G.app _) (ULift.ext _ _ (functor_ext_thin fun k ↦ ?_)))
    refine (hk k).trans ?_
    fin_cases k <;> rfl
  have e₀ := face 0 h' fun k ↦ by fin_cases k <;> rfl
  have e₁ := face 1 (h.trans h') fun k ↦ by fin_cases k <;> rfl
  have e₂ := face 2 h fun k ↦ by fin_cases k <;> rfl
  have key := Canon.isEquivalenceEdge_triangle_left t (by rwa [e₂])
  rwa [e₀, e₁] at key

/-- Cones over comparable functors which the map compares by equivalences are colimits at the same
time. -/
theorem isColimitCylinder_coneCylinder_iff_of_le (j j' : K ⥤ L) {d : L}
    (hle : ∀ s, j.obj s ≤ j'.obj s) (h : ∀ s, j'.obj s ≤ d)
    (hinv : ∀ s, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (edgeAt G (hle s)))) :
    SSet.IsColimitCylinder (coneCylinder G j fun s ↦ (hle s).trans (h s)) (valueAt G d) ↔
      SSet.IsColimitCylinder (coneCylinder G j' h) (valueAt G d) := by
  let F : Fin 2 × Fin 2 × K ⥤ L :=
    { obj p := ![![j.obj p.2.2, j'.obj p.2.2] p.1, d] p.2.1
      map {p q} f := homOfLE (by
        obtain ⟨i, a, s⟩ := p
        obtain ⟨i', a', s'⟩ := q
        have hi : i ≤ i' := leOfHom f.1
        have ha : a ≤ a' := leOfHom f.2.1
        have hs : j.obj s ≤ j.obj s' := leOfHom (j.map f.2.2)
        have hs' : j'.obj s ≤ j'.obj s' := leOfHom (j'.map f.2.2)
        fin_cases i <;> fin_cases i' <;> fin_cases a <;> fin_cases a' <;>
          simp_all [hs.trans (hle s'), (hle s).trans (h s)]) }
  let H : (SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y :=
    { app m := ↾fun p ↦ G.app m ⟨Functor.prod'
        (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.2)).toFunctor
        (Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.1.2)).toFunctor
          p.1.1.down) ⋙ F⟩
      naturality m m' φ := ConcreteCategory.hom_ext _ _ fun p ↦
        Eq.trans (congrArg (G.app m') (ULift.ext _ _ (functor_ext_thin fun _ ↦ rfl)))
          (NatTrans.naturality_apply G φ (⟨Functor.prod'
            (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.2)).toFunctor
            (Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.1.2)).toFunctor
              p.1.1.down) ⋙ F⟩ : (SSet.uliftFunctor.{u, 0}.obj (nerve L)).obj m)) }
  let L' : SSet.Homotopy (coneCylinder G j fun s ↦ (hle s).trans (h s)) (coneCylinder G j' h) :=
    SSet.Homotopy.ofCylinder H
      (by
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ ↦ ?_
        refine congrArg (G.app m) (ULift.ext _ _ (functor_ext_thin fun c ↦ ?_))
        show ![j.obj (x.obj c), d] ((SSet.stdSimplex.objEquiv t).toOrderHom c) =
          (coneFunctor j fun s ↦ (hle s).trans (h s)).obj
            ((SSet.stdSimplex.objEquiv t).toOrderHom c, x.obj c)
        rw [coneFunctor_obj])
      (by
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ ↦ ?_
        refine congrArg (G.app m) (ULift.ext _ _ (functor_ext_thin fun c ↦ ?_))
        show ![j'.obj (x.obj c), d] ((SSet.stdSimplex.objEquiv t).toOrderHom c) =
          (coneFunctor j' h).obj ((SSet.stdSimplex.objEquiv t).toOrderHom c, x.obj c)
        rw [coneFunctor_obj])
  have hd : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (edgeAt G (le_refl d))) := by
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (SSet.isEquivalenceEdge_σ (valueAt G d))
    refine (SSet.σ_naturality_apply G 0 _).symm.trans ?_
    exact congrArg (G.app _) (ULift.ext _ _ (functor_ext_thin fun k ↦ by fin_cases k <;> rfl))
  have hL : L'.IsInvertible := fun ⟨⟨x⟩, t⟩ ↦ by
    have key : ∀ b : Fin 2, (SSet.stdSimplex.objEquiv t).toOrderHom 0 = b →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (edgeAt G (show
          ![j.obj (x.obj 0), d] b ≤ ![j'.obj (x.obj 0), d] b by
            fin_cases b <;> simp [hle (x.obj 0)]))) := by
      intro b _
      fin_cases b
      exacts [hinv (x.obj 0), hd]
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ (key _ rfl)
    refine congrArg (G.app (op ⦋1⦌)) (ULift.ext _ _ (functor_ext_thin fun c ↦ ?_))
    fin_cases c <;> rfl
  refine SSet.IsColimitCylinder.iff_of_homotopy L' hL (SSet.Edge.mk (edgeAt G (le_refl d)) ?_ ?_)
    (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) rfl hd) ?_
  · exact (SSet.δ_naturality_apply G 1 _).symm.trans
      (congrArg (G.app _) (ULift.ext _ _ (functor_ext_thin fun k ↦ by fin_cases k; rfl)))
  · exact (SSet.δ_naturality_apply G 0 _).symm.trans
      (congrArg (G.app _) (ULift.ext _ _ (functor_ext_thin fun k ↦ by fin_cases k; rfl)))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ ↦ ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply G (SSet.stdSimplex.objEquiv t).op _)
    refine congrArg (G.app m) (ULift.ext _ _ (functor_ext_thin fun c ↦ ?_))
    show ![![j.obj (x.obj c), j'.obj (x.obj c)] ((SSet.stdSimplex.objEquiv t).toOrderHom c), d]
      (1 : Fin 2) = (ComposableArrows.mk₁ (homOfLE (le_refl d))).obj
        ((SSet.stdSimplex.objEquiv t).toOrderHom c)
    generalize (SSet.stdSimplex.objEquiv t).toOrderHom c = b
    fin_cases b <;> rfl

/-- When the cone is a colimit, the value at the inequality from the largest object is an
equivalence. -/
theorem isEquivalenceEdge_edgeAt_of_forall_le {K : Type} [Preorder K] (j : K ⥤ L) {d : L}
    (h : ∀ s, j.obj s ≤ d) {t : K} (ht : ∀ s, s ≤ t)
    (hc : SSet.IsColimitCylinder (coneCylinder G j h) (valueAt G d)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (edgeAt G (h t))) := by
  let Φ : Fin 1 ⥤ K := (Functor.const _).obj t
  have hΦ : ∀ l, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ))) := fun l ↦ by
    have thin : ∀ A B : StructuredArrow l Φ, Subsingleton (A ⟶ B) := fun A B ↦
      ⟨fun _ _ ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _)⟩
    let T : StructuredArrow l Φ := StructuredArrow.mk (Y := (0 : Fin 1)) (homOfLE (ht l))
    exact isWeakEquivalence_terminalFrom_nerve_of_subsingleton id T (fun _ _ ↦ thin _ _)
      (fun A ↦ ⟨𝟙 A⟩)
      (fun A ↦ ⟨StructuredArrow.homMk (eqToHom (Subsingleton.elim A.right 0))
        (Subsingleton.elim _ _)⟩)
      fun f ↦ ⟨f⟩
  have key := (SSet.IsColimitCylinder.precomp_iff (ι₁_coneCylinder G j h)
    (SSet.uliftFunctor.{u, 0}.map (nerveMap Φ)) fun H H' e ↦
      SSet.coconeSpace_o.isColimitCocone_reindex_final Φ hΦ H H' e).2 hc
  rw [coneCylinder_precomp] at key
  have hu : ∀ {m : SimplexCategoryᵒᵖ}
      (a b : (SSet.uliftFunctor.{u, 0}.obj (nerve (Fin 1))).obj m), a = b := fun a b ↦
    ULift.ext _ _ (functor_ext_thin fun _ ↦ Subsingleton.elim _ _)
  have hK : IsTerminal (SSet.uliftFunctor.{u, 0}.obj (nerve (Fin 1))) :=
    IsTerminal.ofUniqueHom (fun _ ↦ SSet.const ⟨ComposableArrows.mk₀ 0⟩)
      fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ hu _ _
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
    (key.isEquivalenceEdge_leg_of_isTerminal hK ⟨ComposableArrows.mk₀ 0⟩)
  refine congrArg (G.app (op ⦋1⦌)) (ULift.ext _ _ (functor_ext_thin fun c ↦ ?_))
  fin_cases c <;> rfl

end Canon
