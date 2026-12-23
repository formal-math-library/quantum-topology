import Canon.AlgebraicTopology.Quasicategory.Cosmos.KanExtension
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat

/-!
# Limits of diagrams in the 2-category of categories

`RightExtension.IsDiagramLimit` defines limits in any bicategory, by pointwise right extensions
along a map to a 2-terminal object. In the 2-category of categories these are the ordinary limit
cones (`isDiagramLimit_iff`).
-/

open CategoryTheory Bicategory Limits

namespace ComplementaryLemmas.CatDiagramLimits

universe v u

section Plain

variable {D E J A : Type*} [Category* D] [Category* E] [Category* J] [Category* A]
  (h : D ⥤ E) (g : D ⥤ J) (F : J ⥤ A) (G : E ⥤ A)

/-- Limit cones `G e` over `F`, natural in `e`, form a right Kan extension of `g ⋙ F` along `h` when
`(h, g) : D ⥤ E × J` is full and essentially surjective. -/
theorem existsUnique_natTrans
    (surj : ∀ e j, ∃ d, Nonempty (h.obj d ≅ e) ∧ Nonempty (g.obj d ≅ j))
    (full : ∀ (d d' : D) (a : h.obj d ⟶ h.obj d') (b : g.obj d ⟶ g.obj d'),
      ∃ θ : d ⟶ d', h.map θ = a ∧ g.map θ = b)
    (l : ∀ e, (Functor.const J).obj (G.obj e) ⟶ F)
    (nat : ∀ {e e' : E} (a : e ⟶ e') (j : J), G.map a ≫ (l e').app j = (l e).app j)
    (lim : ∀ e, IsLimit (Cone.mk (G.obj e) (l e)))
    (r : E ⥤ A) (ρ : h ⋙ r ⟶ g ⋙ F) :
    ∃! μ : r ⟶ G, ∀ d, μ.app (h.obj d) ≫ (l (h.obj d)).app (g.obj d) = ρ.app d := by
  have key : ∀ (d d' : D) (a : h.obj d ⟶ h.obj d') (b : g.obj d ⟶ g.obj d'),
      r.map a ≫ ρ.app d' = ρ.app d ≫ F.map b := fun d d' a b => by
    obtain ⟨θ, rfl, rfl⟩ := full d d' a b
    exact ρ.naturality θ
  choose d p q using surj
  let leg (e : E) (j : J) : r.obj e ⟶ F.obj j :=
    r.map (p e j).some.inv ≫ ρ.app (d e j) ≫ F.map (q e j).some.hom
  have leg_nat : ∀ {e e' : E} {j j' : J} (a : e ⟶ e') (b : j ⟶ j'),
      r.map a ≫ leg e' j' = leg e j ≫ F.map b := fun {e e' j j'} a b => by
    have k := key (d e j) (d e' j') ((p e j).some.hom ≫ a ≫ (p e' j').some.inv)
      ((q e j).some.hom ≫ b ≫ (q e' j').some.inv)
    have k' := congrArg (fun z => r.map (p e j).some.inv ≫ z ≫ F.map (q e' j').some.hom) k
    simpa [leg, ← Functor.map_comp, ← Functor.map_comp_assoc] using k'
  have leg_eq : ∀ x, leg (h.obj x) (g.obj x) = ρ.app x := fun x => by
    have k := key (d (h.obj x) (g.obj x)) x (p _ _).some.hom (q _ _).some.hom
    simp only [leg, ← k]
    simp [← Functor.map_comp_assoc]
  let c (e : E) : Cone F := Cone.mk (r.obj e) ⟨fun j => leg e j, fun {j j'} b => by
    simpa using leg_nat (𝟙 e) b⟩
  have fac (e : E) (j : J) : (lim e).lift (c e) ≫ (l e).app j = leg e j := (lim e).fac (c e) j
  have ln (e : E) {j j' : J} (b : j ⟶ j') : (l e).app j ≫ F.map b = (l e).app j' := by
    simpa using ((l e).naturality b).symm
  refine ⟨{ app := fun e => (lim e).lift (c e)
            naturality := fun e e' a => (lim e').hom_ext fun j => ?_ }, fun x => ?_, fun μ hμ => ?_⟩
  · dsimp only
    rw [Category.assoc, fac, Category.assoc, nat, fac]
    simpa using leg_nat a (𝟙 j)
  · exact (fac _ _).trans (leg_eq x)
  · ext e
    refine (lim e).hom_ext fun j => ?_
    dsimp only
    rw [fac]
    simp only [leg, ← hμ, Category.assoc, NatTrans.naturality_assoc]
    rw [ln, nat]

end Plain

section Kan

/-- The universal property of a right Kan extension in a bicategory, in terms of 2-cells. -/
theorem nonempty_isKan_iff {B : Type*} [Bicategory B] {a b c : B} {k : a ⟶ b} {g : a ⟶ c}
    (t : RightExtension k g) :
    Nonempty t.IsKan ↔ ∀ (r : b ⟶ c) (ρ : k ≫ r ⟶ g),
      ∃! μ : r ⟶ t.extension, k ◁ μ ≫ t.counit = ρ := by
  constructor
  · rintro ⟨H⟩ r ρ
    let s : RightExtension k g := .mk r ρ
    refine ⟨(H.from s).left, CostructuredArrow.w (H.from s), fun μ hμ => ?_⟩
    exact congrArg CommaMorphism.left
      (IsTerminal.hom_ext H (CostructuredArrow.homMk μ hμ : s ⟶ t) (H.from s))
  · intro h
    choose μ hμ using h
    exact ⟨IsTerminal.ofUniqueHom
      (fun s : RightExtension k g =>
        CostructuredArrow.homMk (μ s.extension s.counit) (hμ s.extension s.counit).1)
      fun (s : RightExtension k g) m => CostructuredArrow.hom_ext _ _
        ((hμ s.extension s.counit).2 m.left (CostructuredArrow.w m))⟩

/-- The universal property of a right Kan extension in the 2-category of categories, in terms of
natural transformations. -/
theorem nonempty_isKan_iff_natTrans {a b c : Cat.{v, u}} {k : a ⟶ b} {g : a ⟶ c}
    (t : RightExtension k g) :
    Nonempty t.IsKan ↔ ∀ (r : b ⥤ c) (ρ : k.toFunctor ⋙ r ⟶ g.toFunctor),
      ∃! μ : r ⟶ t.extension.toFunctor, ∀ j,
        μ.app (k.toFunctor.obj j) ≫ t.counit.toNatTrans.app j = ρ.app j := by
  rw [nonempty_isKan_iff]
  constructor
  · intro h r ρ
    obtain ⟨μ, hμ, hu⟩ := h ⟨r⟩ ⟨ρ⟩
    refine ⟨μ.toNatTrans, fun j => ?_, fun ν hν => ?_⟩
    · exact congrArg (fun z => Cat.Hom₂.toNatTrans z |>.app j) hμ
    · exact congrArg Cat.Hom₂.toNatTrans (hu ⟨ν⟩ (Cat.Hom₂.ext (NatTrans.ext (funext hν))))
  · intro h r ρ
    obtain ⟨μ, hμ, hu⟩ := h r.toFunctor ρ.toNatTrans
    refine ⟨⟨μ⟩, Cat.Hom₂.ext (NatTrans.ext (funext hμ)),
      fun ν hν => Cat.Hom₂.ext (hu _ fun j => ?_)⟩
    exact congrArg (fun z => Cat.Hom₂.toNatTrans z |>.app j) hν

end Kan

section Terminal

/-- The functor from the one-object category with value `x`. -/
abbrev pick {A : Cat.{v, u}} (x : A) : Cat.chosenTerminal.{v, u} ⟶ A :=
  ⟨(Functor.const _).obj x⟩

/-- The 2-cell between functors from the one-object category given by a map between the images of
two objects. -/
abbrev pickMap {A A' : Cat.{v, u}} (F : A ⟶ A') {x y : A}
    (b : F.toFunctor.obj x ⟶ F.toFunctor.obj y) : pick x ≫ F ⟶ pick y ≫ F :=
  ⟨{ app := fun _ => b
     naturality := fun i j _ => by
      change F.toFunctor.map (𝟙 x) ≫ b = b ≫ F.toFunctor.map (𝟙 y)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id] }⟩

/-- The one-object category is 2-terminal in the 2-category of categories. -/
theorem isTwoTerminal_chosenTerminal : IsTwoTerminal Cat.chosenTerminal.{v, u} := fun x => by
  have e (u u' : x ⟶ Cat.chosenTerminal.{v, u}) : u = u' :=
    Cat.chosenTerminalIsTerminal.hom_ext u u'
  have e' (p q : Cat.chosenTerminal.{v, u}) (f g : p ⟶ q) : f = g :=
    ULift.ext _ _ (Subsingleton.elim _ _)
  exact ⟨⟨⟨(Functor.const _).obj ⟨⟨⟨⟩⟩⟩⟩⟩, fun u u' => ⟨⟨⟨eqToHom (e _ _)⟩, fun z =>
    Cat.Hom₂.ext (NatTrans.ext (funext fun j => e' _ _ _ _))⟩⟩⟩

variable {one : Cat.{v, u}} (h : IsTwoTerminal one)
include h

/-- Between two objects of a 2-terminal category there is exactly one map. -/
theorem nonempty_unique (x y : one) : Nonempty (Unique (x ⟶ y)) := by
  obtain ⟨U⟩ := (h Cat.chosenTerminal.{v, u}).2 (pick x) (pick y)
  refine ⟨⟨⟨U.default.toNatTrans.app ⟨⟨⟨⟩⟩⟩⟩, fun f => ?_⟩⟩
  exact congrArg (fun z : pick x ⟶ pick y => z.toNatTrans.app ⟨⟨⟨⟩⟩⟩)
    (U.uniq ⟨(Functor.const _).map f⟩)

/-- The map between two objects of a 2-terminal category. -/
noncomputable def homOf (x y : one) : x ⟶ y :=
  (nonempty_unique h x y).some.default

theorem eq_homOf {x y : one} (f : x ⟶ y) : f = homOf h x y :=
  (nonempty_unique h x y).some.uniq f

theorem hom_eq {x y : one} (f g : x ⟶ y) : f = g :=
  (eq_homOf h f).trans (eq_homOf h g).symm

/-- Any two objects of a 2-terminal category are isomorphic. -/
noncomputable def isoOf (x y : one) : x ≅ y :=
  ⟨homOf h x y, homOf h y x, hom_eq h _ _, hom_eq h _ _⟩

/-- A 2-terminal category has an object. -/
theorem nonempty_obj : Nonempty one :=
  (h Cat.chosenTerminal.{v, u}).1.map fun F => F.toFunctor.obj ⟨⟨⟨⟩⟩⟩

end Terminal

section Limit

variable {a c one : Cat.{v, u}} {bang : a ⟶ one} {f : a ⟶ c}

/-- The cone over `f` with vertex the value at `x` of a right extension of `f` along `a ⟶ one`, for
a 2-terminal `one`. -/
noncomputable abbrev coneOf (h : IsTwoTerminal one) (t : RightExtension bang f) (x : one) :
    Cone f.toFunctor where
  pt := t.extension.toFunctor.obj x
  π :=
    { app := fun j => t.extension.toFunctor.map (homOf h x (bang.toFunctor.obj j)) ≫
        t.counit.toNatTrans.app j
      naturality := fun j j' b => by
        have := t.counit.toNatTrans.naturality b
        have e : homOf h x (bang.toFunctor.obj j) ≫ bang.toFunctor.map b =
          homOf h x (bang.toFunctor.obj j') := hom_eq h _ _
        rw [← e]
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
          Functor.map_comp, Category.assoc]
        exact congrArg _ this }

/-- The pasting of a right extension `t` of `f` along `a ⟶ one`, `one` 2-terminal, with a square,
in terms of the cones given by `t`. -/
theorem pasteSquare_counit_app (h : IsTwoTerminal one) (t : RightExtension bang f)
    {d e : Cat.{v, u}} {g : d ⟶ a} {k : d ⟶ e} {m : e ⟶ one} (α : k ≫ m ⟶ g ≫ bang) (j : d) :
    (t.pasteSquare α).counit.toNatTrans.app j =
      (coneOf h t (m.toFunctor.obj (k.toFunctor.obj j))).π.app (g.toFunctor.obj j) := by
  have e : α.toNatTrans.app j = homOf h (m.toFunctor.obj (k.toFunctor.obj j))
    (bang.toFunctor.obj (g.toFunctor.obj j)) := eq_homOf h _
  change 𝟙 _ ≫ t.extension.toFunctor.map (α.toNatTrans.app j) ≫ 𝟙 _ ≫
    t.counit.toNatTrans.app (g.toFunctor.obj j) = _
  rw [e]
  exact (Category.id_comp _).trans (congrArg _ (Category.id_comp _))

/-- In the 2-category of categories, a right extension `t` of `f` along `a ⟶ one`, with `one`
2-terminal, is a limit of `f` exactly when its values are limit cones over `f` in the ordinary
sense. -/
theorem isDiagramLimit_iff (h : IsTwoTerminal one) (t : RightExtension bang f) :
    t.IsDiagramLimit ↔ ∀ x, Nonempty (IsLimit (coneOf h t x)) := by
  constructor
  · intro ht x
    have H := (nonempty_isKan_iff_natTrans t).1 ht.2.1
    have H' (s : Cone f.toFunctor) : ∃! μ : (Functor.const one).obj s.pt ⟶ t.extension.toFunctor,
        ∀ j, μ.app (bang.toFunctor.obj j) ≫ t.counit.toNatTrans.app j = s.π.app j :=
      H ((Functor.const one).obj s.pt) ⟨s.π.app, fun i j b => s.π.naturality b⟩
    choose μ hμ hu using H'
    refine ⟨⟨fun s => (μ s).app x, fun s j => ?_, fun s m hm => ?_⟩⟩
    · refine Eq.trans ?_ (hμ s j)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.counit.toNatTrans.app j) ?_)
      exact ((μ s).naturality (homOf h x (bang.toFunctor.obj j))).symm.trans (Category.id_comp _)
    · let ν : (Functor.const one).obj s.pt ⟶ t.extension.toFunctor :=
        { app := fun y => m ≫ t.extension.toFunctor.map (homOf h x y)
          naturality := fun y y' b => by
            have e : homOf h x y ≫ b = homOf h x y' := hom_eq h _ _
            rw [← e, Functor.map_comp]
            exact (Category.id_comp _).trans (Category.assoc _ _ _).symm }
      have e : ν = μ s := hu s ν fun j => (Category.assoc _ _ _).trans (hm j)
      rw [← e]
      change m = m ≫ t.extension.toFunctor.map (homOf h x x)
      rw [← eq_homOf h (𝟙 x), CategoryTheory.Functor.map_id, Category.comp_id]
  · intro ht
    have nat {y y' : one} (b : y ⟶ y') (j : a) :
        t.extension.toFunctor.map b ≫ (coneOf h t y').π.app j = (coneOf h t y).π.app j := by
      have e : b ≫ homOf h y' (bang.toFunctor.obj j) = homOf h y (bang.toFunctor.obj j) :=
        hom_eq h _ _
      simp only [← e, Functor.map_comp, Category.assoc]
    refine ⟨h, (nonempty_isKan_iff_natTrans t).2 fun r ρ => ?_, fun d e g k m α hα =>
      (nonempty_isKan_iff_natTrans _).2 fun r ρ => ?_⟩
    · obtain ⟨μ, hμ, hu⟩ := existsUnique_natTrans bang.toFunctor (𝟭 a) f.toFunctor
        t.extension.toFunctor (fun x j => ⟨j, ⟨isoOf h _ _⟩, ⟨Iso.refl _⟩⟩)
        (fun i j b b' => ⟨b', hom_eq h _ _, rfl⟩) (fun x => (coneOf h t x).π) nat
        (fun x => (ht x).some) r ⟨ρ.app, fun i j b => ρ.naturality b⟩
      have e (j : a) : (coneOf h t (bang.toFunctor.obj j)).π.app j = t.counit.toNatTrans.app j := by
        simp only [← eq_homOf h (𝟙 (bang.toFunctor.obj j)), CategoryTheory.Functor.map_id]
        exact Category.id_comp _
      exact ⟨μ, fun j => (congrArg _ (e j).symm).trans (hμ j),
        fun ν hν => hu ν fun j => (congrArg _ (e j)).trans (hν j)⟩
    · have key := existsUnique_natTrans k.toFunctor g.toFunctor f.toFunctor
        (m.toFunctor ⋙ t.extension.toFunctor) (fun y j => ?_) (fun i j b b' => ?_)
        (fun y => (coneOf h t (m.toFunctor.obj y)).π) (fun b j => nat _ j)
        (fun x => (ht _).some) r ⟨ρ.app, fun i j b => ρ.naturality b⟩
      · simp only [pasteSquare_counit_app h]
        exact key
      · obtain ⟨U⟩ := (h Cat.chosenTerminal.{v, u}).2 (pick y ≫ m) (pick j ≫ bang)
        obtain ⟨x, i, i', -⟩ := hα.lift _ (pick y) (pick j) U.default
        exact ⟨x.toFunctor.obj ⟨⟨⟨⟩⟩⟩, ⟨(Cat.Hom.toNatIso i).app ⟨⟨⟨⟩⟩⟩⟩,
          ⟨(Cat.Hom.toNatIso i').app ⟨⟨⟨⟩⟩⟩⟩⟩
      · obtain ⟨U⟩ := (h Cat.chosenTerminal.{v, u}).2 ((pick i ≫ k) ≫ m) (pick j ≫ g ≫ bang)
        obtain ⟨θ, hθ, hθ'⟩ := hα.lift₂ _ (pick i) (pick j) (pickMap k b) (pickMap g b')
          ((U.uniq _).trans (U.uniq _).symm)
        exact ⟨θ.toNatTrans.app ⟨⟨⟨⟩⟩⟩,
          congrArg (fun z : pick i ≫ k ⟶ pick j ≫ k => z.toNatTrans.app ⟨⟨⟨⟩⟩⟩) hθ,
          congrArg (fun z : pick i ≫ g ⟶ pick j ≫ g => z.toNatTrans.app ⟨⟨⟨⟩⟩⟩) hθ'⟩

/-- A cone over `f` as a right extension of `f` along `a ⟶ one`, constant on `one`. -/
abbrev extOf (bang : a ⟶ one) (s : Cone f.toFunctor) : RightExtension bang f :=
  .mk ⟨(Functor.const one).obj s.pt⟩ ⟨⟨s.π.app, fun _ _ b => s.π.naturality b⟩⟩

/-- The cones given by `extOf bang s` are copies of `s`. -/
noncomputable def coneOfExtOf (h : IsTwoTerminal one) (s : Cone f.toFunctor) (x : one) :
    coneOf h (extOf bang s) x ≅ s :=
  Cone.ext (Iso.refl _) fun _ => rfl

/-- Isomorphic right extensions give isomorphic cones. -/
noncomputable def coneOfIso (h : IsTwoTerminal one) {t t' : RightExtension bang f} (i : t ≅ t')
    (x : one) : coneOf h t x ≅ coneOf h t' x :=
  let e := Cat.Hom.toNatIso ((CostructuredArrow.proj _ _).mapIso i)
  Cone.ext (e.app x) fun j => by
    have w : e.hom.app (bang.toFunctor.obj j) ≫ t'.counit.toNatTrans.app j =
        t.counit.toNatTrans.app j :=
      congrArg (fun z : bang ≫ t.extension ⟶ f => z.toNatTrans.app j) (CostructuredArrow.w i.hom)
    change t.extension.toFunctor.map _ ≫ t.counit.toNatTrans.app j =
      e.hom.app x ≫ t'.extension.toFunctor.map _ ≫ t'.counit.toNatTrans.app j
    rw [← w]
    exact (e.hom.naturality_assoc _ _)

end Limit

end ComplementaryLemmas.CatDiagramLimits
