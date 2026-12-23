import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.BasedTensorHom
import Canon.Topology.Category.CompactlyGenerated.SmashMonoidal

open CategoryTheory PointedTop KTop KTopStar MonoidalCategory Topology

noncomputable section

attribute [local instance] KTopStar.instMonoidal

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

namespace WSpace

/-- The evaluation `T(A, A') × F(A) → F(A')`, `(n, x) ↦ F(n)(x)`, of a functor `F` from `W` to
based k-spaces, on the k-product `k(T(A, A') × F(A))`, where `T(A, A')` carries the k-ification of
the compact-open topology (MMSS's `T` is compactly generated, and there the hom spaces are the
function spaces `F(A, A')`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the passage on the based compactly generated spaces `T` and the evaluation maps of
a continuous functor into `T`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def kEval (F : FiniteCW.{0} ⥤ KTopStar.Obj.{0}) (A A' : FiniteCW.{0}) :
    Pr (kify (A.obj ⟶ A'.obj)) (F.obj A).right → (F.obj A').right :=
  fun z => ap (F.map (ObjectProperty.homMk (fromK (fromP z).1))).right (fromP z).2

/-- A W-space in MMSS's regime: a functor `X : W → T` into based k-spaces (`KTopStar.Obj`) that
is continuous, read uncurried: the evaluation `T(A, A') × X(A) → X(A')` is continuous on the
k-product (the curried form `T(A, A') → T(X(A), X(A'))` is not proved here); and `X` is based:
the zero map `A → ∗ → A'` goes to the zero map.
`KTopStar.Obj` is wider than the print's `T`: its levels are k-spaces, not required weak
Hausdorff.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1 (printed
p. 7, pdf p. 7; the definition of a `D`-space as a continuous based functor `D → T`), with
`D = W` (Example 4.6).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
structure KWSpace where
  /-- The underlying functor `W → T`. -/
  toFunctor : FiniteCW.{0} ⥤ KTopStar.Obj.{0}
  /-- Evaluation `T(A, A') × X(A) → X(A')` is continuous on the k-product. -/
  continuous_eval : ∀ A A' : FiniteCW.{0}, Continuous (kEval toFunctor A A')
  /-- The zero map `A → A'` goes to the zero map `X(A) → X(A')`. -/
  map_const : ∀ A A' : FiniteCW.{0},
    toFunctor.map (ObjectProperty.homMk (const A.obj A'.obj)) =
      bmk (fun _ => base (toFunctor.obj A')) continuous_const rfl

namespace KWSpace

/-- A standing W-space `X` (over `Top`, with jointly continuous evaluation) as a W-space in
based k-spaces: level `A` is `k(X(A))` based at `∗`, maps are those of `X`. The evaluation stays
continuous on the k-product: `k(T(A, A')) × k(X(A)) → T(A, A') × X(A)` is continuous, and a
continuous map out of a k-space stays continuous into `k(X(A'))`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the passage fixing `T` as based compactly generated spaces, in which W-spaces
take values).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def ofW (X : WT) : KWSpace where
  toFunctor :=
    { obj A := ofPt (kify (X.obj A)) (toK (X.obj A).base)
      map g := bmk (fun x => toK ((X.map g).1 (fromK x)))
        (continuous_toK_comp _ ((X.map g).1.continuous.comp
          WithGeneratedByTopology.continuous_equiv))
        (congrArg toK (X.map g).2)
      map_id A := Under.UnderMorphism.ext (hom_ext' fun x => by
        show toK ((X.map (𝟙 A)).1 (fromK x)) = x
        rw [X.map_id]
        rfl)
      map_comp g g' := Under.UnderMorphism.ext (hom_ext' fun x => by
        show toK ((X.map (g ≫ g')).1 (fromK x)) = toK ((X.map g').1 ((X.map g).1 (fromK x)))
        rw [X.map_comp]
        rfl) }
  continuous_eval A A' := by
    have h1 : Continuous fun n : WithGeneratedByTopology KTest.{0} (A.obj ⟶ A'.obj) => fromK n :=
      WithGeneratedByTopology.continuous_equiv
    have h2 : Continuous fun x : WithGeneratedByTopology KTest.{0} (X.obj A) => fromK x :=
      WithGeneratedByTopology.continuous_equiv
    have h3 : Continuous fun z : Pr (kify (A.obj ⟶ A'.obj)) (kify (X.obj A)) => fromP z :=
      WithGeneratedByTopology.continuous_equiv
    have : UCompactlyGeneratedSpace.{0} (Pr (kify (A.obj ⟶ A'.obj)) (kify (X.obj A))) :=
      (KTop.isGeneratedBy_iff _).1 (Pr (kify (A.obj ⟶ A'.obj)) (kify (X.obj A))).property
    have h4 : Continuous fun z : Pr (kify (A.obj ⟶ A'.obj)) (kify (X.obj A)) =>
        (X.map (ObjectProperty.homMk (fromK (fromP z).1) : A ⟶ A')).1 (fromK (fromP z).2) :=
      continuous_from_uCompactlyGeneratedSpace _ fun S s =>
        (X.continuous_map A A' (fun t : S => fromK (fromP (s t)).1)
          (ContinuousEval.continuous_eval.comp ((continuous_subtype_val.comp ((h1.comp
            (continuous_fst.comp (h3.comp s.continuous))).comp continuous_fst)).prodMk
              continuous_snd))).comp
                (continuous_id.prodMk (h2.comp (continuous_snd.comp (h3.comp s.continuous))))
    exact continuous_toK_comp _ h4
  map_const A A' := Under.UnderMorphism.ext (hom_ext' fun x => by
    show toK ((X.map (ObjectProperty.homMk (const A.obj A'.obj))).1 (fromK x)) =
      toK (X.obj A').base
    rw [X.map_const]
    rfl)

/-- The evaluation of the levelwise smash `A ↦ X(A) ∧ B` is continuous on the k-product, for
every W-space `X` in based k-spaces and EVERY based k-space `B` (no compactness, no isolated
basepoint): `k(T(A, A') × (X(A) ∧ B)) → X(A') ∧ B`, `(n, [x, b]) ↦ [X(n)(x), b]`. Its composite
with `k(T(A, A') × k(X(A) × B)) → k(T(A, A') × (X(A) ∧ B))` is
`(n, (x, b)) ↦ [X(n)(x), b]`, continuous from the evaluation of `X`; and the k-product with
`T(A, A')` preserves the quotient (`KTopStar.tensorQuot`). In `Top` this can fail
(`WSpace.not_continuous_smash_eval`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the passages on based compactly generated spaces and on the levelwise smash of a
W-space with a based space).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_kEval_smash (X : KWSpace) (B : KTopStar.Obj.{0}) (A A' : FiniteCW.{0}) :
    Continuous (kEval (X.toFunctor ⋙ tensorRight B) A A') := by
  refine tensorQuot (kify (A.obj ⟶ A'.obj)) (Pr (X.toFunctor.obj A).right B.right)
    (smashK (X.toFunctor.obj A') B) (wedgeRel (X.toFunctor.obj A) B)
    (kEval (X.toFunctor ⋙ tensorRight B) A A') ?_
  let φ : Pr (kify (A.obj ⟶ A'.obj)) (Pr (X.toFunctor.obj A).right B.right) ⟶
      Pr (X.toFunctor.obj A').right B.right :=
    plift (plift (pfst _ _) (psnd _ _ ≫ pfst _ _) ≫ KTop.mk _ (X.continuous_eval A A'))
      (psnd _ _ ≫ psnd _ _)
  exact continuous_quot_mk.comp φ.hom.hom.continuous

/-- The tensor `X ∧ B` of a W-space `X` in based k-spaces with a based k-space `B`: level `A` is
the k-smash `X(A) ∧ B` (`KTopStar.smash`), a map `g` goes to `X(g) ∧ B`; the underlying functor
is `X ⋙ (− ∧ B)` for the monoidal structure `(kTop_*, ∧, S⁰)`. `B` is any based k-space.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the passage defining the tensor of a W-space with a based space levelwise by the
smash product).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smash (X : KWSpace) (B : KTopStar.Obj.{0}) : KWSpace where
  toFunctor := X.toFunctor ⋙ tensorRight B
  continuous_eval := continuous_kEval_smash X B
  map_const A A' := by
    refine Under.UnderMorphism.ext (hom_ext' (smash_ind fun x b => ?_))
    show smk (ap (X.toFunctor.map (ObjectProperty.homMk (const A.obj A'.obj))).right x) b =
      base (KTopStar.smash (X.toFunctor.obj A') B)
    rw [X.map_const]
    exact smk_base_left b

/-- Bridge to the levels `smashBased X B` of `Top`: for a standing W-space `X` and a based space
`B`, the map `[x, b] ↦ [x, b]` from the level `k(X(A)) ∧ k(B)` of the tensor in based k-spaces to
the `Top` level `X(A) ∧ B` is continuous, and it commutes with the maps of the two functors. (The
k-smash has the finer topology; the evaluation of the `Top` levels may fail to be continuous,
`WSpace.not_continuous_smashBased_eval`, while that of the k-levels never does.)

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7), where the tensor of a W-space with a based space is defined levelwise.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem ofW_smash_toSmashBased (X : WT) (B : PointedTop.{0}) {A A' : FiniteCW.{0}}
    (g : A ⟶ A') :
    ∃ c : ∀ C : FiniteCW.{0},
        ((ofW X).smash (ofPt (kify B) (toK B.base))).toFunctor.obj C |>.right →
          (smashBased X B).obj C,
      (∀ C, Continuous (c C)) ∧
      (∀ C (x : X.obj C) (b : B), c C (smk (toK x) (toK b)) = SmashProduct.mk _ _ x b) ∧
      ∀ w, c A' (ap (((ofW X).smash (ofPt (kify B) (toK B.base))).toFunctor.map g).right w) =
        ((smashBased X B).map g).1 (c A w) := by
  refine ⟨fun C => smashLift (A := (ofW X).toFunctor.obj C) (B := ofPt (kify B) (toK B.base))
    (fun x b => SmashProduct.mk (X.obj C).base B.base (fromK (T := X.obj C) x)
      (fromK (T := B) b)) (SmashProduct.mk (X.obj C).base B.base (X.obj C).base B.base)
    (fun _ => Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩)
    (fun _ => Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩), fun C => ?_, fun _ _ _ => rfl,
    smash_ind fun _ _ => rfl⟩
  have h2 : Continuous fun x : WithGeneratedByTopology KTest.{0} (X.obj C) => fromK x :=
    WithGeneratedByTopology.continuous_equiv
  have hB : Continuous fun b : WithGeneratedByTopology KTest.{0} B => fromK b :=
    WithGeneratedByTopology.continuous_equiv
  have h3 : Continuous fun z : Pr (kify (X.obj C)) (kify B) => fromP z :=
    WithGeneratedByTopology.continuous_equiv
  have h4 := (h2.comp (continuous_fst.comp h3)).prodMk (hB.comp (continuous_snd.comp h3))
  have h5 := (continuous_quot_mk (r := fun z z' : X.obj C × B =>
    (z.1 = (X.obj C).base ∨ z.2 = B.base) ∧ (z'.1 = (X.obj C).base ∨ z'.2 = B.base))).comp h4
  exact continuous_quot_lift _ h5

/-- The tensor `X ∧ B` is functorial in both variables: a natural map `f : X → Y` of underlying
functors and a based map `g : B → B'` give `f ∧ g : X ∧ B → Y ∧ B'`, levelwise
`[x, b] ↦ [f_A(x), g(b)]` (the k-smash of `f_A` and `g`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7), where the levelwise tensor of a W-space with a based space is introduced.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashHom {X Y : KWSpace} (f : X.toFunctor ⟶ Y.toFunctor) {B B' : KTopStar.Obj.{0}}
    (g : B ⟶ B') : (smash X B).toFunctor ⟶ (smash Y B').toFunctor where
  app A := f.app A ⊗ₘ g
  naturality A A' h := by
    change (X.toFunctor.map h ▷ B) ≫ (f.app A' ⊗ₘ g) = (f.app A ⊗ₘ g) ≫ (Y.toFunctor.map h ▷ B')
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      f.naturality, Category.id_comp, Category.comp_id]

end KWSpace

end WSpace
