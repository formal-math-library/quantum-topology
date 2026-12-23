/-
Lifting with prescribed faces.
-/
import Canon.Lemmas.HigherFusion.Pants.FibrantDiagrams

/-!
# Lifting with prescribed faces

A map of diagrams on a product `C × E` that lifts against all monomorphisms lifts maps of diagrams
on `E` at every object `c₀` of `C`, with prescribed restrictions to any faces of `c₀`.

## Main results

* `AdditionalLemmas.CircleCore.exists_lift_walls`
-/

universe u

open CategoryTheory Simplicial Opposite Limits
open HigherFusion.Pants (copies copiesMap mono_copiesMap)
open MorphismProperty (monomorphisms)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {C : Type*} [Category.{0} C] {E : Type*} [Category E] {c₀ : C} {A B : E ⥤ SSet.{u}}

/-- The part of `B` at a morphism out of `c₀`: all of it if the morphism passes through one of the
faces `s`, and the image of `A` otherwise. -/
def walls (i : A ⟶ B) {ι : Type*} {c : ι → C} (s : ∀ j, c₀ ⟶ c j) {d : C} (r : c₀ ⟶ d) (e : E) :
    (B.obj e).Subcomplex where
  obj l := {b | (∃ j, ∃ t : c j ⟶ d, s j ≫ t = r) ∨ ∃ a, (i.app e).app l a = b}
  map θ _ h := h.imp id fun ⟨a, ha⟩ =>
    ⟨(A.obj e).map θ a, (NatTrans.naturality_apply (i.app e) θ a).trans (congrArg _ ha)⟩

theorem map_mem_walls (i : A ⟶ B) {ι : Type*} {c : ι → C} (s : ∀ j, c₀ ⟶ c j) {d d' : C}
    (r : c₀ ⟶ d) (g : d ⟶ d') {e e' : E} (f : e ⟶ e') {l} (b : (B.obj e).obj l)
    (h : b ∈ (walls i s r e).obj l) : (B.map f).app l b ∈ (walls i s (r ≫ g) e').obj l :=
  h.imp (fun ⟨j, t, ht⟩ => ⟨j, t ≫ g, by rw [← ht, Category.assoc]⟩)
    fun ⟨a, ha⟩ => ⟨(A.map f).app l a,
      (congrArg (fun t => t.app l a) (i.naturality f)).trans (congrArg ((B.map f).app l) ha)⟩

/-- A map at one object and its restrictions, along a morphism of the product. -/
theorem curry_map_app {Y : C × E ⥤ SSet.{u}} {c : C} (b : B ⟶ (Functor.curry.obj Y).obj c)
    {d d' : C × E} (r : c ⟶ d.1) (g : d ⟶ d') {l} (x : (B.obj d.2).obj l) :
    ((b ≫ (Functor.curry.obj Y).map (r ≫ g.1)).app d'.2).app l ((B.map g.2).app l x) =
      (Y.map g).app l (((b ≫ (Functor.curry.obj Y).map r).app d.2).app l x) := by
  have h₁ : ((𝟙 c, g.2) : (c, d.2) ⟶ (c, d'.2)) ≫ ((r ≫ g.1, 𝟙 d'.2) : (c, d'.2) ⟶ d') =
      ((r, 𝟙 d.2) : (c, d.2) ⟶ d) ≫ g :=
    Prod.ext (Category.id_comp _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have h₂ := congrArg (fun t => (Y.map t).app l ((b.app d.2).app l x)) h₁
  rw [Y.map_comp, Y.map_comp] at h₂
  exact (congrArg _ (congrArg (fun t => t.app l x) (b.naturality g.2))).trans h₂

/-- **Lifting with prescribed faces.** -/
theorem exists_lift_walls {X Y : C × E ⥤ SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms (C × E ⥤ SSet.{u})).rlp p) (i : A ⟶ B) [Mono i] {ι : Type*} {c : ι → C}
    (s : ∀ j, c₀ ⟶ c j) (a : A ⟶ (Functor.curry.obj X).obj c₀)
    (b : B ⟶ (Functor.curry.obj Y).obj c₀) (v : ∀ j, B ⟶ (Functor.curry.obj X).obj (c j))
    (hab : a ≫ (Functor.curry.map p).app c₀ = i ≫ b)
    (hva : ∀ j, i ≫ v j = a ≫ (Functor.curry.obj X).map (s j))
    (hvb : ∀ j, v j ≫ (Functor.curry.map p).app (c j) = b ≫ (Functor.curry.obj Y).map (s j))
    (hv : ∀ {j j' d} (t : c j ⟶ d) (t' : c j' ⟶ d), s j ≫ t = s j' ≫ t' →
      v j ≫ (Functor.curry.obj X).map t = v j' ≫ (Functor.curry.obj X).map t') :
    ∃ w : B ⟶ (Functor.curry.obj X).obj c₀, i ≫ w = a ∧ w ≫ (Functor.curry.map p).app c₀ = b ∧
      ∀ j, w ≫ (Functor.curry.obj X).map (s j) = v j := by
  have hi {e : E} {l} : Function.Injective ((i.app e).app l) :=
    (mono_iff_injective _).1 inferInstance
  have h₁ {d : C} {r : c₀ ⟶ d} {j} {t : c j ⟶ d} (h : s j ≫ t = r) :
      i ≫ v j ≫ (Functor.curry.obj X).map t = a ≫ (Functor.curry.obj X).map r := by
    rw [← h, Functor.map_comp, reassoc_of% hva]
  have ht (d : C × E) (l) (x : ((copies B (walls i s) (map_mem_walls i s)).obj d).obj l) :
      ∃ z : (X.obj d).obj l,
        (∀ j (t : c j ⟶ d.1), s j ≫ t = x.1.1 →
          z = ((v j ≫ (Functor.curry.obj X).map t).app d.2).app l x.1.2) ∧
        ∀ a', (i.app d.2).app l a' = x.1.2 →
          z = ((a ≫ (Functor.curry.obj X).map x.1.1).app d.2).app l a' := by
    obtain ⟨j, t, h⟩ | ⟨a', ha'⟩ := x.2
    · refine ⟨((v j ≫ (Functor.curry.obj X).map t).app d.2).app l x.1.2, fun j' t' h' => ?_,
        fun a' ha' => ?_⟩
      · rw [hv t t' (h.trans h'.symm)]
      · rw [← ha', ← h₁ h]
        rfl
    · refine ⟨((a ≫ (Functor.curry.obj X).map x.1.1).app d.2).app l a', fun j t h => ?_,
        fun a'' ha'' => ?_⟩
      · rw [← ha', ← h₁ h]
        rfl
      · rw [hi (ha'.trans ha''.symm)]
  choose t ht using ht
  let T : copies B (walls i s) (map_mem_walls i s) ⟶ X :=
    { app d :=
        { app l := ↾t d l
          naturality l l' θ := by
            ext x
            obtain ⟨j, t', h⟩ | ⟨a', ha'⟩ := x.2
            · refine ((ht d l' _).1 j t' h).trans ?_
              exact (NatTrans.naturality_apply ((v j ≫ (Functor.curry.obj X).map t').app d.2) θ
                _).trans (congrArg ((X.obj d).map θ) ((ht d l x).1 j t' h)).symm
            · refine ((ht d l' _).2 ((A.obj d.2).map θ a') ?_).trans ?_
              · exact (NatTrans.naturality_apply (i.app d.2) θ a').trans
                  (congrArg ((B.obj d.2).map θ) ha')
              · exact (NatTrans.naturality_apply
                  ((a ≫ (Functor.curry.obj X).map x.1.1).app d.2) θ a').trans
                    (congrArg ((X.obj d).map θ) ((ht d l x).2 a' ha')).symm }
      naturality d d' g := by
        ext l x
        obtain ⟨j, t', h⟩ | ⟨a', ha'⟩ := x.2
        · refine ((ht d' l _).1 j (t' ≫ g.1) ?_).trans ((curry_map_app (v j) t' g x.1.2).trans
            (congrArg ((X.map g).app l) ((ht d l x).1 j t' h)).symm)
          rw [← Category.assoc, h]
          rfl
        · refine ((ht d' l _).2 ((A.map g.2).app l a') ?_).trans ((curry_map_app a x.1.1 g a').trans
            (congrArg ((X.map g).app l) ((ht d l x).2 a' ha')).symm)
          exact (congrArg (fun t => t.app l a') (i.naturality g.2)).trans
            (congrArg ((B.map g.2).app l) ha') }
  let T' : copies B (fun _ _ => ⊤) (fun _ _ _ _ _ _ _ _ => trivial) ⟶ Y :=
    { app d :=
        { app l := ↾fun x => ((b ≫ (Functor.curry.obj Y).map x.1.1).app d.2).app l x.1.2
          naturality l l' θ := by
            ext x
            exact NatTrans.naturality_apply ((b ≫ (Functor.curry.obj Y).map x.1.1).app d.2) θ _ }
      naturality d d' g := by
        ext l x
        exact curry_map_app b x.1.1 g x.1.2 }
  let k := copiesMap (hS := map_mem_walls i s) (S' := fun _ _ => ⊤)
    (hS' := fun _ _ _ _ _ _ _ _ => trivial) fun _ _ => le_top
  have sq : CommSq T k p T' := ⟨by
    ext d l x
    obtain ⟨j, t', h⟩ | ⟨a', ha'⟩ := x.2
    · refine (congrArg ((p.app d).app l) ((ht d l x).1 j t' h)).trans ?_
      have e : (v j ≫ (Functor.curry.obj X).map t') ≫ (Functor.curry.map p).app d.1 =
          b ≫ (Functor.curry.obj Y).map x.1.1 := by
        rw [Category.assoc, (Functor.curry.map p).naturality, reassoc_of% hvb, ← Functor.map_comp,
          h]
      exact congrArg (fun t => (t.app d.2).app l x.1.2) e
    · refine (congrArg ((p.app d).app l) ((ht d l x).2 a' ha')).trans ?_
      have e : (a ≫ (Functor.curry.obj X).map x.1.1) ≫ (Functor.curry.map p).app d.1 =
          i ≫ b ≫ (Functor.curry.obj Y).map x.1.1 := by
        rw [Category.assoc, (Functor.curry.map p).naturality, reassoc_of% hab]
      exact (congrArg (fun t => (t.app d.2).app l a') e).trans
        (congrArg (((b ≫ (Functor.curry.obj Y).map x.1.1).app d.2).app l) ha')⟩
  have := hp k (mono_copiesMap (hS := map_mem_walls i s) _)
  obtain ⟨⟨G, hG, hG'⟩⟩ := (inferInstance : sq.HasLift).exists_lift
  let w : B ⟶ (Functor.curry.obj X).obj c₀ :=
    { app e :=
        { app l := ↾fun b => (G.app (c₀, e)).app l ⟨(𝟙 _, b), trivial⟩
          naturality l l' θ := by
            ext b
            exact NatTrans.naturality_apply (G.app (c₀, e)) θ ⟨(𝟙 _, b), trivial⟩ }
      naturality e e' f := by
        ext l b
        refine (congrArg ((G.app (c₀, e')).app l) ?_).trans (congrArg
          (fun t => t.app l ⟨(𝟙 _, b), trivial⟩) (G.naturality ((𝟙 c₀, f) : (c₀, e) ⟶ (c₀, e'))))
        exact Subtype.ext (Prod.ext (Category.comp_id _).symm rfl) }
  have hwG {c : C} (r : c₀ ⟶ c) {e : E} {l} (b : (B.obj e).obj l) :
      ((w ≫ (Functor.curry.obj X).map r).app e).app l b =
        (G.app (c, e)).app l ⟨(r, b), trivial⟩ := by
    refine (congrArg (fun t => t.app l ⟨(𝟙 _, b), trivial⟩)
      (G.naturality ((r, 𝟙 e) : (c₀, e) ⟶ (c, e)))).symm.trans (congrArg ((G.app (c, e)).app l) ?_)
    exact Subtype.ext (Prod.ext (Category.id_comp _) (congrArg (fun t => t.app l b) (B.map_id e)))
  refine ⟨w, ?_, ?_, fun j => ?_⟩
  · ext e l a'
    refine (congrArg (fun t => (t.app (c₀, e)).app l
      ⟨(𝟙 c₀, (i.app e).app l a'), .inr ⟨a', rfl⟩⟩) hG).trans (((ht _ _ _).2 a' rfl).trans ?_)
    exact congrArg (fun t => (t.app e).app l a')
      ((congrArg (a ≫ ·) ((Functor.curry.obj X).map_id c₀)).trans (Category.comp_id a))
  · ext e l b'
    refine (congrArg (fun t => (t.app (c₀, e)).app l ⟨(𝟙 c₀, b'), trivial⟩) hG').trans ?_
    exact congrArg (fun t => (t.app e).app l b')
      ((congrArg (b ≫ ·) ((Functor.curry.obj Y).map_id c₀)).trans (Category.comp_id b))
  · ext e l b'
    refine (hwG (s j) b').trans ((congrArg (fun t => (t.app (c j, e)).app l
      ⟨(s j, b'), .inl ⟨j, 𝟙 _, Category.comp_id _⟩⟩) hG).trans
        (((ht _ _ _).1 j (𝟙 _) (Category.comp_id _)).trans ?_))
    exact congrArg (fun t => (t.app e).app l b')
      ((congrArg (v j ≫ ·) ((Functor.curry.obj X).map_id (c j))).trans (Category.comp_id _))

end AdditionalLemmas.CircleCore

end
