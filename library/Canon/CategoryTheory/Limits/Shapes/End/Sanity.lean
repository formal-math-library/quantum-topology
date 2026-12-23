import Canon.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Types.End
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

universe u v u' w v₁ u₁

open CategoryTheory Opposite Limits

namespace CategoryTheory.Limits.Sanity

/-- The bifunctor `(i, j) ↦ (F i ⟶ G j)` of two functors `F G : J ⥤ Type u`. -/
abbrev homBifunctor {J : Type u} [SmallCategory J] (F G : J ⥤ Type u) : Jᵒᵖ ⥤ J ⥤ Type u :=
  F.op ⋙ coyoneda ⋙ (Functor.whiskeringLeft J (Type u) (Type u)).obj G

/-- Characterisation: the end of `(i, j) ↦ (F i ⟶ G j)` in types is the set of natural
transformations `F ⟶ G`. Fails if the end forgets the wedge condition (the bare product
`∏_j H(j, j)`), takes the limit over all pairs `(i, j)`, or swaps the two legs' variance.
Catalogue: ht-def-end. -/
theorem end_homBifunctor_equiv {J : Type u} [SmallCategory J] (F G : J ⥤ Type u) :
    Nonempty (end_ (homBifunctor F G) ≃ (F ⟶ G)) := by
  refine ⟨(((limit.isLimit _).conePointUniqueUpToIso
    (Types.wedgeIsLimit.{0} (homBifunctor F G))).toEquiv).trans ?_⟩
  exact
    { toFun x := { app j := x.1 j, naturality i j f := (x.2 f).symm }
      invFun η := ⟨fun j => η.app j, fun i j f => (η.naturality f).symm⟩
      left_inv x := rfl
      right_inv η := rfl }

variable {C : Type u'} [Category.{v} C]

/-- Degenerate case: over the one-object discrete category the end is `H(*, *)`, its leg an
isomorphism. Over this category `(*, *)` is the one pair, so the product over all pairs also satisfies it. Fails if the end is a product over objects and arrows rather than
the equalizer of `∏_j H(j, j) ⇉ ∏_f H(j, j')`. Catalogue: ht-def-end. -/
theorem isIso_end_π_punit (H : (Discrete PUnit.{1})ᵒᵖ ⥤ Discrete PUnit.{1} ⥤ C) [HasEnd H] :
    IsIso (end_.π H ⟨⟨⟩⟩) := by
  refine ⟨end_.lift (fun ⟨⟨⟩⟩ => 𝟙 _) (fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ f => ?_), ?_, ?_⟩
  · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    simp
  · exact end_.hom_ext fun ⟨⟨⟩⟩ => by simp
  · simp

/-- Degenerate case: over the one-object discrete category the coend is `H(*, *)`, its leg an
isomorphism. Over this category `(*, *)` is the one pair, so the coproduct over all pairs passes
this test, and so does the bare coproduct `∐_j H(j, j)`. Fails if the coend is a coproduct over
objects and arrows rather
than the coequalizer of `∐_f H(j', j) ⇉ ∐_j H(j, j)`. Catalogue: ht-def-coend-2. -/
theorem isIso_coend_ι_punit (H : (Discrete PUnit.{1})ᵒᵖ ⥤ Discrete PUnit.{1} ⥤ C)
    [HasCoend H] : IsIso (coend.ι H ⟨⟨⟩⟩) := by
  refine ⟨coend.desc (fun ⟨⟨⟩⟩ => 𝟙 _) (fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ f => ?_), ?_, ?_⟩
  · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    simp
  · simp
  · exact coend.hom_ext fun ⟨⟨⟩⟩ => by simp

/-- The constant bifunctor on `Discrete Bool` with value a point. -/
abbrev pointBool : (Discrete Bool)ᵒᵖ ⥤ Discrete Bool ⥤ Type :=
  (Functor.const _).obj ((Functor.const _).obj PUnit)

/-- Non-instance: over the discrete category on two objects the coend of the point bifunctor is
the two-point set, so its two legs differ. The colimit over `Jᵒᵖ × J` passes this check: over
`Discrete Bool` that product is discrete, not connected, so the summands at `(false, false)` and
`(true, true)` stay apart. The bare coproduct `∐_j H(j, j)` passes it too.
Fails if the coend is a single
coequalizer collapsing the summands. Catalogue: ht-def-coend-2. -/
theorem coend_ι_false_ne_true :
    coend.ι pointBool ⟨false⟩ PUnit.unit ≠ coend.ι pointBool ⟨true⟩ PUnit.unit := by
  intro h
  have := congrArg (coend.desc (F := pointBool) (X := Bool) (fun j => ↾fun _ => j.as)
    (fun ⟨i⟩ ⟨j⟩ f => by obtain rfl := Discrete.eq_of_hom f; rfl)) h
  simp only [← ConcreteCategory.comp_apply, coend.ι_desc] at this
  exact Bool.false_ne_true this

/-- The co-Yoneda bifunctor `(i, j) ↦ (i ⟶ a) × F j` of an object `a` and a functor
`F : J ⥤ Type u`. -/
abbrev coyonedaBifunctor {J : Type u} [SmallCategory J] (a : J) (F : J ⥤ Type u) :
    Jᵒᵖ ⥤ J ⥤ Type u where
  obj i :=
    { obj j := (unop i ⟶ a) × F.obj j
      map g := ↾fun x => (x.1, F.map g x.2) }
  map f := { app j := ↾fun x => (f.unop ≫ x.1, x.2) }

/-- Co-Yoneda: the coend of `(i, j) ↦ (i ⟶ a) × F j` in types is `F a`. Fails if the coend is the
bare coproduct `∐_j H(j, j)` (over the walking arrow `0 ⟶ 1`, with `a = 1` and `F` a point,
that has two points, not one), or the colimit over all pairs `(i, j)` (over `Discrete Bool`, with
`F` a point, that has two points, not one). Catalogue: ht-def-coend-2. -/
theorem coend_coyonedaBifunctor_equiv {J : Type u} [SmallCategory J] (a : J) (F : J ⥤ Type u) :
    Nonempty (coend (coyonedaBifunctor a F) ≃ F.obj a) := by
  refine ⟨((colimit.isColimit _).coconePointUniqueUpToIso
    (Types.cowedgeIsColimit.{0} (coyonedaBifunctor a F))).toEquiv.trans ?_⟩
  exact
    { toFun := Quot.lift (fun p => F.map p.2.1 p.2.2) (by
        rintro _ _ ⟨f, ⟨g, x⟩⟩
        simp)
      invFun x := Quot.mk _ ⟨a, (𝟙 a, x)⟩
      left_inv := by
        rintro ⟨j, g, x⟩
        have h := Quot.sound (r := Types.coendRel.{0} (coyonedaBifunctor a F))
          (Types.coendRel.mk.{0} g ((𝟙 a, x) : (a ⟶ a) × F.obj j))
        simp at h
        exact h.symm
      right_inv x := by simp }

/-- Non-degenerate case over the walking arrow `0 ⟶ 1`: in the co-Yoneda coend at `1` of the point
functor, the legs at `0` and at `1` meet. Fails if the coend is the bare coproduct `∐_j H(j, j)`,
which keeps the two summands apart. Catalogue: ht-def-coend-2. -/
theorem coend_ι_coyoneda_zero_eq_one :
    coend.ι (coyonedaBifunctor (1 : Fin 2) ((Functor.const _).obj PUnit.{1})) 0
        (homOfLE (by decide), PUnit.unit) =
      coend.ι (coyonedaBifunctor (1 : Fin 2) ((Functor.const _).obj PUnit.{1})) 1
        (𝟙 _, PUnit.unit) := by
  have h := ConcreteCategory.congr_hom (coend.condition
    (coyonedaBifunctor (1 : Fin 2) ((Functor.const _).obj PUnit.{1})) (homOfLE (by decide) :
      (0 : Fin 2) ⟶ 1)) ((𝟙 (1 : Fin 2), PUnit.unit) : ((1 : Fin 2) ⟶ 1) × PUnit)
  exact h

/-- Riehl, Remark 1.2.5: the coend of a bifunctor constant in its first variable,
`(i, j) ↦ F j`, is the colimit of `F`. Over a category with a non-identity arrow `f : i ⟶ j` the
coend identifies `x` in the summand at `i` with `F f x` in the summand at `j`; fails if the coend
is the bare coproduct `∐_j H(j, j)` (over the walking arrow `0 ⟶ 1` with `F` constant at a
point that coproduct has two points, the colimit one). Catalogue: ht-def-coend-2. -/
theorem nonempty_coend_const_iso_colimit {J : Type u} [SmallCategory J] (F : J ⥤ C)
    [HasCoend ((Functor.const Jᵒᵖ).obj F)] [HasColimit F] :
    Nonempty (coend ((Functor.const Jᵒᵖ).obj F) ≅ colimit F) := by
  refine ⟨{ hom := coend.desc (fun j => colimit.ι F j) (fun i j f => by simp)
            inv := colimit.desc F
              { pt := coend ((Functor.const Jᵒᵖ).obj F)
                ι := { app j := coend.ι ((Functor.const Jᵒᵖ).obj F) j
                       naturality i j f := by
                         simpa using (coend.condition ((Functor.const Jᵒᵖ).obj F) f).symm } }
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · exact coend.hom_ext fun j => by simp
  · exact colimit.hom_ext fun j => by simp

/-- The constant bifunctor on the walking arrow `Fin 2` (one non-identity arrow `0 ⟶ 1`) with
value a point. -/
abbrev pointFin2 : (Fin 2)ᵒᵖ ⥤ Fin 2 ⥤ Type :=
  (Functor.const _).obj ((Functor.const _).obj PUnit)

/-- Over the walking arrow `0 ⟶ 1` the coend of the point bifunctor is a point: the arrow
identifies the diagonal element of `H(0, 0)` with that of `H(1, 1)`. Fails if the coend is the
bare coproduct `∐_j H(j, j)`, which drops the identification along the arrow and has two points.
Catalogue: ht-def-coend-2. -/
theorem coend_pointFin2_subsingleton : Subsingleton (coend pointFin2) := by
  obtain ⟨e⟩ := nonempty_coend_const_iso_colimit ((Functor.const (Fin 2)).obj PUnit.{1})
  have h (x : colimit ((Functor.const (Fin 2)).obj PUnit.{1})) :
      x = colimit.ι ((Functor.const (Fin 2)).obj PUnit.{1}) 1 PUnit.unit := by
    obtain ⟨j, ⟨⟩, rfl⟩ := Types.jointly_surjective' x
    exact (types_congr_hom
      (colimit.w ((Functor.const (Fin 2)).obj PUnit.{1}) (homOfLE (Fin.le_last j))) _).symm
  exact ⟨fun a b => e.toEquiv.injective ((h _).trans (h _).symm)⟩

/-- Agreement of Mathlib's `coend`, `Cowedge`, `HasCoend` and `coend.ι` with Riehl's definition
of the coend of `H : Jᵒᵖ × J → C` (Mathlib curries `H`). First, a `Cowedge H` is a family of
arrows out of the `H(j, j)` making Riehl's square (1.2.3) commute for every `f : i ⟶ j`. Second,
`HasCoend H` holds exactly when Riehl's coend exists: an object `P` with arrows `H(j, j) ⟶ P`
making (1.2.3) commute and universal with that property, every other such family factoring
through it by a unique arrow. Third, where `HasCoend H` holds, `coend H` with the legs
`coend.ι H j` is such an object. The description as the coequalizer of
`∐_{f : j → j'} H(j', j) ⇉ ∐_j H(j, j)` is `coend_coequalizer_agreement`.
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Definitions 1.1.4, 1.1.6.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, Chapter X.
See more: Loregian, Coend calculus, arXiv:1501.02503, Remark 1.2.4, eq. (1.27); Exercise 1.9.
Catalogue: ht-def-coend-2. -/
theorem coend_mathlib_agreement {J : Type u₁} [Category.{v₁} J] (H : Jᵒᵖ ⥤ J ⥤ C) :
    (∀ (c : Cowedge H) ⦃i j : J⦄ (f : i ⟶ j),
        (H.map f.op).app i ≫ c.π i = (H.obj (op j)).map f ≫ c.π j) ∧
      (HasCoend H ↔ ∃ (P : C) (ι : ∀ j, (H.obj (op j)).obj j ⟶ P),
        (∀ ⦃i j : J⦄ (f : i ⟶ j), (H.map f.op).app i ≫ ι i = (H.obj (op j)).map f ≫ ι j) ∧
          ∀ (X : C) (g : ∀ j, (H.obj (op j)).obj j ⟶ X),
            (∀ ⦃i j : J⦄ (f : i ⟶ j),
              (H.map f.op).app i ≫ g i = (H.obj (op j)).map f ≫ g j) →
              ∃! φ : P ⟶ X, ∀ j, ι j ≫ φ = g j) ∧
      ∀ [HasCoend H],
        (∀ ⦃i j : J⦄ (f : i ⟶ j),
          (H.map f.op).app i ≫ coend.ι H i = (H.obj (op j)).map f ≫ coend.ι H j) ∧
          ∀ (X : C) (g : ∀ j, (H.obj (op j)).obj j ⟶ X),
            (∀ ⦃i j : J⦄ (f : i ⟶ j),
              (H.map f.op).app i ≫ g i = (H.obj (op j)).map f ≫ g j) →
              ∃! φ : coend H ⟶ X, ∀ j, coend.ι H j ≫ φ = g j := by
  refine ⟨fun c _ _ f => Cowedge.condition c f, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact ⟨coend H, coend.ι H, fun _ _ f => coend.condition H f, fun X g hg =>
      ⟨coend.desc g hg, fun j => coend.ι_desc g hg j,
        fun φ hφ => coend.hom_ext fun j => (hφ j).trans (coend.ι_desc g hg j).symm⟩⟩
  · rintro ⟨P, ι, hι, hP⟩
    have hE (E : Cowedge H) : ∃! φ : P ⟶ E.pt, ∀ j, ι j ≫ φ = E.π j :=
      hP E.pt E.π fun _ _ f => Cowedge.condition E f
    exact HasColimit.mk ⟨Cowedge.mk (F := H) P ι hι, Multicofork.IsColimit.mk _
      (fun E => (hE E).exists.choose) (fun E j => (hE E).exists.choose_spec j)
      (fun E m hm => (hE E).unique hm (hE E).exists.choose_spec)⟩
  · intro h
    exact ⟨fun _ _ f => coend.condition H f, fun X g hg =>
      ⟨coend.desc g hg, fun j => coend.ι_desc g hg j,
        fun φ hφ => coend.hom_ext fun j => (hφ j).trans (coend.ι_desc g hg j).symm⟩⟩

/-- Agreement of Mathlib's `end_`, `Wedge`, `HasEnd` and `end_.π` with Riehl's definition of the
end of `H : Jᵒᵖ × J → C` (Mathlib curries `H`), the dual of the coend's. First, a `Wedge H` is a
family of arrows into the `H(j, j)` making the dual of Riehl's square (1.2.3) commute for every
`f : i ⟶ j`. Second, `HasEnd H` holds exactly when Riehl's end exists: an object `P` with arrows
`P ⟶ H(j, j)` making the dual squares commute and universal with that property, every other such
family factoring through it by a unique arrow. Third, where `HasEnd H` holds, `end_ H` with the
legs `end_.π H j` is such an object. The description as the equalizer of
`∏_j H(j, j) ⇉ ∏_{f : j → j'} H(j, j')` is `end_equalizer_agreement`.
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Loregian, Coend calculus, arXiv:1501.02503, Definition 1.1.6.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, Chapter X.
See more: Loregian, Coend calculus, arXiv:1501.02503, Remark 1.2.4, eq. (1.26).
Catalogue: ht-def-end. -/
theorem end_mathlib_agreement {J : Type u₁} [Category.{v₁} J] (H : Jᵒᵖ ⥤ J ⥤ C) :
    (∀ (c : Wedge H) ⦃i j : J⦄ (f : i ⟶ j),
        c.ι i ≫ (H.obj (op i)).map f = c.ι j ≫ (H.map f.op).app j) ∧
      (HasEnd H ↔ ∃ (P : C) (π : ∀ j, P ⟶ (H.obj (op j)).obj j),
        (∀ ⦃i j : J⦄ (f : i ⟶ j), π i ≫ (H.obj (op i)).map f = π j ≫ (H.map f.op).app j) ∧
          ∀ (X : C) (g : ∀ j, X ⟶ (H.obj (op j)).obj j),
            (∀ ⦃i j : J⦄ (f : i ⟶ j),
              g i ≫ (H.obj (op i)).map f = g j ≫ (H.map f.op).app j) →
              ∃! φ : X ⟶ P, ∀ j, φ ≫ π j = g j) ∧
      ∀ [HasEnd H],
        (∀ ⦃i j : J⦄ (f : i ⟶ j),
          end_.π H i ≫ (H.obj (op i)).map f = end_.π H j ≫ (H.map f.op).app j) ∧
          ∀ (X : C) (g : ∀ j, X ⟶ (H.obj (op j)).obj j),
            (∀ ⦃i j : J⦄ (f : i ⟶ j),
              g i ≫ (H.obj (op i)).map f = g j ≫ (H.map f.op).app j) →
              ∃! φ : X ⟶ end_ H, ∀ j, φ ≫ end_.π H j = g j := by
  refine ⟨fun c _ _ f => Wedge.condition c f, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact ⟨end_ H, end_.π H, fun _ _ f => end_.condition H f, fun X g hg =>
      ⟨end_.lift g hg, fun j => end_.lift_π g hg j,
        fun φ hφ => end_.hom_ext fun j => (hφ j).trans (end_.lift_π g hg j).symm⟩⟩
  · rintro ⟨P, π, hπ, hP⟩
    have hE (E : Wedge H) : ∃! φ : E.pt ⟶ P, ∀ j, φ ≫ π j = E.ι j :=
      hP E.pt E.ι fun _ _ f => Wedge.condition E f
    exact HasLimit.mk ⟨Wedge.mk (F := H) P π hπ, Multifork.IsLimit.mk _
      (fun E => (hE E).exists.choose) (fun E j => (hE E).exists.choose_spec j)
      (fun E m hm => (hE E).unique hm (hE E).exists.choose_spec)⟩
  · intro h
    exact ⟨fun _ _ f => end_.condition H f, fun X g hg =>
      ⟨end_.lift g hg, fun j => end_.lift_π g hg j,
        fun φ hφ => end_.hom_ext fun j => (hφ j).trans (end_.lift_π g hg j).symm⟩⟩

/-- Agreement of Mathlib's `coend` and `coend.ι` with the coend of EKMM, described as the
coequalizer of the pair of maps `∐_{f : j → j'} H(j', j) ⇉ ∐_j H(j, j)`. Where those two
coproducts exist, the arrow out of `∐_j H(j, j)` whose restriction to the summand at `j` is
`coend.ι H j` equalizes the two maps, and every arrow out of `∐_j H(j, j)` that equalizes them
factors through it by a unique arrow out of `coend H`. Fails if the coend is the bare coproduct
`∐_j H(j, j)` or drops either of the two maps.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, Chapter X.
See more: Loregian, Coend calculus, arXiv:1501.02503, Exercise 1.9; Riehl, Algebraic model structures,
arXiv:0910.2733.
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 1.7.
Catalogue: ht-def-coend-2. -/
theorem coend_coequalizer_agreement {J : Type u₁} [Category.{v₁} J] (H : Jᵒᵖ ⥤ J ⥤ C)
    [HasCoend H] [HasCoproduct fun f : Arrow J => (H.obj (op f.right)).obj f.left]
    [HasCoproduct fun j : J => (H.obj (op j)).obj j] :
    Sigma.desc (fun f : Arrow J => (H.map f.hom.op).app f.left ≫
        Sigma.ι (fun j : J => (H.obj (op j)).obj j) f.left) ≫ Sigma.desc (coend.ι H) =
      Sigma.desc (fun f : Arrow J => (H.obj (op f.right)).map f.hom ≫
        Sigma.ι (fun j : J => (H.obj (op j)).obj j) f.right) ≫ Sigma.desc (coend.ι H) ∧
    ∀ (X : C) (k : (∐ fun j : J => (H.obj (op j)).obj j) ⟶ X),
      Sigma.desc (fun f : Arrow J => (H.map f.hom.op).app f.left ≫
          Sigma.ι (fun j : J => (H.obj (op j)).obj j) f.left) ≫ k =
        Sigma.desc (fun f : Arrow J => (H.obj (op f.right)).map f.hom ≫
          Sigma.ι (fun j : J => (H.obj (op j)).obj j) f.right) ≫ k →
      ∃! φ : coend H ⟶ X, Sigma.desc (coend.ι H) ≫ φ = k := by
  refine ⟨Sigma.hom_ext _ _ fun f => by simpa using coend.condition H f.hom, fun X k hk => ?_⟩
  have hc : ∀ ⦃i j : J⦄ (f : i ⟶ j),
      (H.map f.op).app i ≫ Sigma.ι (fun j : J => (H.obj (op j)).obj j) i ≫ k =
        (H.obj (op j)).map f ≫ Sigma.ι (fun j : J => (H.obj (op j)).obj j) j ≫ k := by
    intro i j f
    simpa using Sigma.ι (fun f : Arrow J => (H.obj (op f.right)).obj f.left) (Arrow.mk f) ≫= hk
  refine ⟨coend.desc (fun j => Sigma.ι (fun j : J => (H.obj (op j)).obj j) j ≫ k) hc,
    Sigma.hom_ext _ _ fun j => by simp, fun φ hφ => coend.hom_ext fun j => ?_⟩
  simpa using Sigma.ι (fun j : J => (H.obj (op j)).obj j) j ≫= hφ

/-- Agreement of Mathlib's `end_` and `end_.π` with the end of EKMM, obtained by dualizing the
coend: the equalizer of `∏_j H(j, j) ⇉ ∏_{f : j → j'} H(j, j')`,
whose two maps have at the factor of `f` the arrows `F(id, f)` and `F(f, id)`. Where those two
products exist, the arrow into `∏_j H(j, j)` whose factor at `j` is `end_.π H j` equalizes the two
maps, and every arrow into `∏_j H(j, j)` that equalizes them factors through it by a unique arrow
into `end_ H`. Fails if the end is the bare product `∏_j H(j, j)` or drops either of the maps.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, Chapter X.
See more: Loregian, Coend calculus, arXiv:1501.02503, Remark 1.2.4, eq. (1.26).
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Loregian, Coend calculus, arXiv:1501.02503, Definition 1.1.6.
Catalogue: ht-def-end. -/
theorem end_equalizer_agreement {J : Type u₁} [Category.{v₁} J] (H : Jᵒᵖ ⥤ J ⥤ C)
    [HasEnd H] [HasProduct fun f : Arrow J => (H.obj (op f.left)).obj f.right]
    [HasProduct fun j : J => (H.obj (op j)).obj j] :
    Pi.lift (end_.π H) ≫ Pi.lift (fun f : Arrow J =>
        Pi.π (fun j : J => (H.obj (op j)).obj j) f.left ≫ (H.obj (op f.left)).map f.hom) =
      Pi.lift (end_.π H) ≫ Pi.lift (fun f : Arrow J =>
        Pi.π (fun j : J => (H.obj (op j)).obj j) f.right ≫ (H.map f.hom.op).app f.right) ∧
    ∀ (X : C) (k : X ⟶ ∏ᶜ fun j : J => (H.obj (op j)).obj j),
      k ≫ Pi.lift (fun f : Arrow J =>
          Pi.π (fun j : J => (H.obj (op j)).obj j) f.left ≫ (H.obj (op f.left)).map f.hom) =
        k ≫ Pi.lift (fun f : Arrow J =>
          Pi.π (fun j : J => (H.obj (op j)).obj j) f.right ≫ (H.map f.hom.op).app f.right) →
      ∃! φ : X ⟶ end_ H, φ ≫ Pi.lift (end_.π H) = k := by
  refine ⟨Pi.hom_ext _ _ fun f => by simpa using end_.condition H f.hom, fun X k hk => ?_⟩
  have hc : ∀ ⦃i j : J⦄ (f : i ⟶ j),
      (k ≫ Pi.π (fun j : J => (H.obj (op j)).obj j) i) ≫ (H.obj (op i)).map f =
        (k ≫ Pi.π (fun j : J => (H.obj (op j)).obj j) j) ≫ (H.map f.op).app j := by
    intro i j f
    simpa using hk =≫ Pi.π (fun f : Arrow J => (H.obj (op f.left)).obj f.right) (Arrow.mk f)
  refine ⟨end_.lift (fun j => k ≫ Pi.π _ j) hc, Pi.hom_ext _ _ fun j => by simp,
    fun φ hφ => end_.hom_ext fun j => ?_⟩
  simpa using hφ =≫ Pi.π (fun j : J => (H.obj (op j)).obj j) j

end CategoryTheory.Limits.Sanity

