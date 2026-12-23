import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.KTensor
import Canon.Topology.Category.CompactlyGenerated.PointedClosed

universe u

open CategoryTheory PointedTop KTop KTopStar MonoidalCategory Topology

noncomputable section

attribute [local instance] KTopStar.instMonoidal

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

namespace WSpace

namespace KWSpace

/-- The levels of a W-space in based k-spaces lie in the paper's `T`: each `X(A)` is weak
Hausdorff (`KTopStar.IsWH`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7),
where diagram spaces take values in the category `T` of based compactly generated spaces.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def LevelsWH (X : KWSpace) : Prop :=
  ∀ A : FiniteCW.{0}, IsWH (X.toFunctor.obj A)

/-- The tensor keeps the levels in `T`: if every `X(A)` and `B` are weak Hausdorff, so is every
`X(A) ∧ B` (`KTopStar.smashWH`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7),
where the tensor `X ∧ B` is defined levelwise by the smash product.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem levelsWH_smash {X : KWSpace} (hX : X.LevelsWH) {B : KTopStar.Obj.{0}} (hB : IsWH B) :
    (X.smash B).LevelsWH :=
  fun A => smashWH _ _ (hX A) hB

/-- A W-space in based k-spaces whose levels are weak Hausdorff, as the functor `W → T` into the
paper's category `T` of based compactly generated (weak Hausdorff k-) spaces (`KTopStar.TObj`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1 (p. 7),
the definition of a `D`-space as a functor `D → T`, here with `D = W`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def toT (X : KWSpace) (hX : X.LevelsWH) : FiniteCW.{0} ⥤ TObj.{0} :=
  ObjectProperty.lift IsWH X.toFunctor hX

/-- The category of W-spaces in based k-spaces: a map `X → Y` is a natural transformation of the
underlying functors `W → kTop_*`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1 (p. 7),
where maps of `D`-spaces are natural transformations.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
instance category : Category KWSpace :=
  inferInstanceAs (Category (InducedCategory (FiniteCW.{0} ⥤ KTopStar.Obj.{0}) KWSpace.toFunctor))

/-- The tensor `X ∧ B` as a bifunctor `KWSpace × kTop_* → KWSpace`: `(X, B) ↦ X ∧ B`, and a pair
of maps `(f, g)` goes to `f ∧ g` (`smashHom`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7),
where the tensor of a diagram space with a based space is formed levelwise by the smash product.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashBifunctor : KWSpace × KTopStar.Obj.{0} ⥤ KWSpace where
  obj p := p.1.smash p.2
  map {p q} fg := InducedCategory.homMk (smashHom fg.1.hom fg.2)
  map_id p := by
    refine InducedCategory.hom_ext (NatTrans.ext (funext fun A => ?_))
    exact id_tensorHom_id _ _
  map_comp {p q r} fg fg' := by
    refine InducedCategory.hom_ext (NatTrans.ext (funext fun A => ?_))
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

/-- A based map `B → DT(X, Y)`, on points: a family of based maps `ψ_A : B → F_*(X(A), Y(A))`
that the two maps of the equalizer of p. 7 agree on, i.e. `Y(g)(ψ_A b x) = ψ_A' b (X(g) x)` for
every `g : A → A'`. (The space `DT(X, Y)` itself is not built in this file: the paper forms it
over a small skeleton of `D`; it is built over a small model of `W` as `KWSpace.DT`.)

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(pp. 7–8), where the function space `DT(X, Y)` is defined as an equalizer of a pair of maps
between products of the based function spaces `F_*(X(A), Y(A))`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
structure CurriedFamily (X Y : KWSpace) (B : KTopStar.Obj.{0}) where
  /-- The based map `B → F_*(X(A), Y(A))` at each level. -/
  app : ∀ A : FiniteCW.{0}, B ⟶ FStar (X.toFunctor.obj A) (Y.toFunctor.obj A)
  /-- The two maps of the equalizer agree: `Y(g) ∘ ψ_A b = ψ_A' b ∘ X(g)`. -/
  natural : ∀ {A A' : FiniteCW.{0}} (g : A ⟶ A') (b : B.right) (x : (X.toFunctor.obj A).right),
    ap (Y.toFunctor.map g).right (fn (fromK (ap (app A).right b)).1 x) =
      fn (fromK (ap (app A').right b)).1 (ap (X.toFunctor.map g).right x)

/-- The isomorphism (1.2) on points: maps of W-spaces `X ∧ B → Y` correspond to based maps
`B → DT(X, Y)` (families `CurriedFamily`), by the pointed exponential law levelwise: `η` goes to
`b ↦ (x ↦ η_A [x, b])`, and a family `ψ` to `[x, b] ↦ ψ_A b x`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (p. 7), the
adjunction between the tensor `X ∧ B` and the function space `DT(X, Y)`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashHomEquiv (X Y : KWSpace) (B : KTopStar.Obj.{0}) :
    (X.smash B ⟶ Y) ≃ CurriedFamily X Y B where
  toFun η :=
    { app := fun A => pHomEquiv pointedExpLaw _ _ _ (η.hom.app A)
      natural := fun {A A'} g b x =>
        (congrArg (fun f => ap f.right (smk x b)) (η.hom.naturality g)).symm }
  invFun P := InducedCategory.homMk
    { app := fun A => (pHomEquiv pointedExpLaw _ _ _).symm (P.app A)
      naturality := fun A A' g => Under.UnderMorphism.ext (hom_ext' (smash_ind fun x b =>
        (P.natural g b x).symm)) }
  left_inv η := InducedCategory.hom_ext (NatTrans.ext (funext fun A =>
    (pHomEquiv pointedExpLaw _ _ _).symm_apply_apply _))
  right_inv P := by
    cases P
    congr

/-- The standing `Tensor` (`X ∧ K₊`, `K` compact Hausdorff) receives a continuous natural map
from the `B = K₊` case of the tensor in based k-spaces; no homeomorphism is claimed here
(`tensorSmashHomeo`): for every `T : Tensor`, every standing W-space `X` and compact Hausdorff
`K`, the map `[x, k] ↦ [x, k]` from the level `k(X(C)) ∧ k(K₊)` of `(ofW X).smash k(K₊)` to the
k-ified level `k((X ∧ K₊)(C))` of `T` is continuous and commutes with the maps of the two
functors. It is the bridge `ofW_smash_toSmashBased` followed by the inverse of `T.levelHomeo`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(p. 49); §1, unnumbered (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smash_toTensor (T : Tensor) (X : WT) (K : CompHaus.{0}) {A A' : FiniteCW.{0}}
    (g : A ⟶ A') :
    ∃ c : ∀ C : FiniteCW.{0},
        ((ofW X).smash (ofPt (kify (⟨K ⊕ PUnit.{1}, Sum.inr PUnit.unit⟩ : PointedTop.{0}))
          (toK (Sum.inr PUnit.unit)))).toFunctor.obj C |>.right →
          ((ofW ((T.obj.obj X).obj K)).toFunctor.obj C).right,
      (∀ C, Continuous (c C)) ∧
      (∀ C (x : X.obj C) (k : K ⊕ PUnit.{1}), c C (smk (toK x) (toK k)) =
        toK ((T.levelHomeo X K C).symm (SmashProduct.mk _ _ x k))) ∧
      ∀ w, c A' (ap (((ofW X).smash (ofPt (kify (⟨K ⊕ PUnit.{1}, Sum.inr PUnit.unit⟩ :
          PointedTop.{0})) (toK (Sum.inr PUnit.unit)))).toFunctor.map g).right w) =
        ap ((ofW ((T.obj.obj X).obj K)).toFunctor.map g).right (c A w) := by
  obtain ⟨c₀, hc, hmk, hnat⟩ :=
    ofW_smash_toSmashBased X (⟨K ⊕ PUnit.{1}, Sum.inr PUnit.unit⟩ : PointedTop.{0}) g
  refine ⟨fun C w => toK ((T.levelHomeo X K C).symm (c₀ C w)), fun C => ?_,
    fun C x k => congrArg (fun q => toK ((T.levelHomeo X K C).symm q)) (hmk C x k), fun w => ?_⟩
  · exact continuous_toK_comp _ ((T.levelHomeo X K C).symm.continuous.comp (hc C))
  · show toK ((T.levelHomeo X K A').symm (c₀ A' _)) =
      toK ((((T.obj.obj X).obj K).map g).1 ((T.levelHomeo X K A).symm (c₀ A w)))
    rw [hnat w]
    congr 1
    apply (T.levelHomeo X K A').injective
    have e1 := (T.levelHomeo X K A').apply_symm_apply
      (((smashBased X (⟨K ⊕ PUnit.{1}, Sum.inr PUnit.unit⟩ : PointedTop.{0})).map g).1 (c₀ A w))
    have e2 := T.levelHomeo_map_smashBased X K g ((T.levelHomeo X K A).symm (c₀ A w))
    have e3 := (T.levelHomeo X K A).apply_symm_apply (c₀ A w)
    rw [e3] at e2
    exact e1.trans e2.symm

end KWSpace

end WSpace
