import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.AlgebraicTopology.SimplicialSpace.Realization
import Canon.AlgebraicTopology.Theta.Basic
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Subfunctor.Basic

universe u

open CategoryTheory Limits Opposite MonoidalCategory TypeCat

noncomputable section

/-- The category `Γ` of finite based sets and based maps (full subcategory of `Pointed`), an alias
of `FinitePointed` (`Canon.AlgebraicTopology.Theta.Basic`).
Schwede's Γ is the skeleton `{n₊}`; this is an equivalent non-skeletal, non-small (`Type 1`)
model (`printed_isSkeletonOf`).
See more: Schwede, Global homotopy theory, Construction B.20.
Catalogue: ht-def-space, ht-def-category-of-pointed-finite-sets. -/
abbrev FinBasedSet : Type 1 := FinitePointed

namespace FinBasedSet

/-- The based set `n₊ = {0, 1, …, n}`, as `Option (Fin n)` based at `none`:
printed `0` ↔ `none`, printed `i` ↔ `some (i−1)` for `1 ≤ i ≤ n` (the based bijection
`printedPlusIso`; `FinBasedSet.printedPlusIso_hom_succ`).
See more: Schwede, Global homotopy theory, Construction B.20.
Catalogue: ht-def-space. -/
abbrev plus (n : ℕ) : FinBasedSet :=
  ⟨Pointed.of (none : Option (Fin n)), (inferInstance : Finite (Option (Fin n)))⟩

/-- The skeleton `{n₊ | n ∈ ℕ}` of `Γ`, over which coends are taken.
See more: Schwede, Symmetric spectra, §7.4, equation (7.12).
See more: Schwede, Global homotopy theory, Example 4.5.13, equation (4.5.14).
See more: Schwede, Global homotopy theory, Construction B.20.
Catalogue: ht-con-space-extended-by-a-coend. -/
abbrev Skel : Type := InducedCategory FinBasedSet plus

/-- The wedge `A ∨ B = A × {∗} ∪ {∗} × B ⊆ A × B`, based at `(∗, ∗)`.
See more: Schwede, Symmetric spectra, Definition 7.15.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 18.2 (part).
Catalogue: ht-def-special-space. -/
abbrev wedge (A B : FinBasedSet) : FinBasedSet :=
  ⟨⟨{p : A.obj.X × B.obj.X // p.1 = A.obj.point ∨ p.2 = B.obj.point},
    ⟨(A.obj.point, B.obj.point), Or.inl rfl⟩⟩,
    haveI : Finite A.obj.X := A.property; haveI : Finite B.obj.X := B.property; inferInstance⟩

/-- The projection `p_A : A ∨ B → A`, sending `B` to the basepoint.
See more: Schwede, Symmetric spectra, Definition 7.15.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 18.2 (part).
Catalogue: ht-def-special-space. -/
def wedgeFst (A B : FinBasedSet) : wedge A B ⟶ A := ObjectProperty.homMk ⟨fun p => p.1.1, rfl⟩

/-- The projection `p_B : A ∨ B → B`, sending `A` to the basepoint.
See more: Schwede, Symmetric spectra, Definition 7.15.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 18.2 (part).
Catalogue: ht-def-special-space. -/
def wedgeSnd (A B : FinBasedSet) : wedge A B ⟶ B := ObjectProperty.homMk ⟨fun p => p.1.2, rfl⟩

/-- The smash product `A ∧ B = (A × B)/(A ∨ B)`, functorial in both variables.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.17).
Catalogue: ht-con-n-fold-shifted-space-sh-n-x. -/
def smash : FinBasedSet × FinBasedSet ⥤ FinBasedSet where
  obj P := ⟨⟨Quot fun p q : P.1.obj.X × P.2.obj.X => (p.1 = P.1.obj.point ∨ p.2 = P.2.obj.point) ∧
      (q.1 = P.1.obj.point ∨ q.2 = P.2.obj.point), Quot.mk _ (P.1.obj.point, P.2.obj.point)⟩,
    haveI : Finite P.1.obj.X := P.1.property; haveI : Finite P.2.obj.X := P.2.property
    Quot.finite _⟩
  map f := ObjectProperty.homMk
    ⟨Quot.lift (fun p => Quot.mk _ (f.1.hom.toFun p.1, f.2.hom.toFun p.2)) fun _ _ h =>
      Quot.sound ⟨h.1.imp (fun e => (congrArg f.1.hom.toFun e).trans f.1.hom.map_point)
          (fun e => (congrArg f.2.hom.toFun e).trans f.2.hom.map_point),
        h.2.imp (fun e => (congrArg f.1.hom.toFun e).trans f.1.hom.map_point)
          (fun e => (congrArg f.2.hom.toFun e).trans f.2.hom.map_point)⟩,
    Quot.sound ⟨Or.inl f.1.hom.map_point, Or.inl rfl⟩⟩
  map_id _ :=
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => Quot.inductionOn x fun _ => rfl))
  map_comp _ _ :=
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => Quot.inductionOn x fun _ => rfl))

/-- `Δ[1]` based at the vertex `ε`: `Δ[1]_k = Δ([k], [1])`, based at the constant map at `ε`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.21).
Catalogue: ht-con-the-space-x-built-by-homotopy-pullback-from-a-special-space. -/
def simplexOne (ε : Fin 2) : SimplexCategoryᵒᵖ ⥤ FinBasedSet where
  obj k := ⟨⟨k.unop ⟶ SimplexCategory.mk 1, SimplexCategory.const _ _ ε⟩,
    (inferInstance : Finite (k.unop ⟶ SimplexCategory.mk 1))⟩
  map θ := ObjectProperty.homMk ⟨fun f => θ.unop ≫ f, rfl⟩
  map_id _ := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun f => Category.id_comp f))
  map_comp _ _ := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun f => Category.assoc _ _ f))

/-- The simplicial circle `S¹ = Δ[1]/∂Δ[1]`: `Δ([k], [1])` with the constant maps collapsed to
the basepoint.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.17).
Catalogue: ht-con-n-fold-shifted-space-sh-n-x. -/
def circle : SimplexCategoryᵒᵖ ⥤ FinBasedSet where
  obj k := ⟨⟨Quot fun f g : k.unop ⟶ SimplexCategory.mk 1 =>
      (∃ i, f = SimplexCategory.const _ _ i) ∧ ∃ i, g = SimplexCategory.const _ _ i,
    Quot.mk _ (SimplexCategory.const _ _ 0)⟩, Quot.finite _⟩
  map θ := ObjectProperty.homMk ⟨Quot.lift (fun f => Quot.mk _ (θ.unop ≫ f))
      fun _ _ h => Quot.sound
        ⟨h.1.imp fun i hi => by rw [hi]; rfl, h.2.imp fun i hi => by rw [hi]; rfl⟩,
    rfl⟩
  map_id _ := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x =>
    Quot.inductionOn x fun f => congrArg (Quot.mk _) (Category.id_comp f)))
  map_comp _ _ := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x =>
    Quot.inductionOn x fun f => congrArg (Quot.mk _) (Category.assoc _ _ f)))

/-- The quotient map `Δ[1] → S¹`, based for either basepoint `ε` of `Δ[1]`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.21).
Catalogue: ht-con-the-space-x-built-by-homotopy-pullback-from-a-special-space. -/
def simplexOneToCircle (ε : Fin 2) : simplexOne ε ⟶ circle where
  app _ := ObjectProperty.homMk ⟨Quot.mk _, Quot.sound ⟨⟨ε, rfl⟩, ⟨0, rfl⟩⟩⟩
  naturality _ _ _ := InducedCategory.hom_ext (Pointed.Hom.ext rfl)

/-- The simplicial sphere `Sⁿ = S⁰ ∧ S¹ ∧ ⋯ ∧ S¹` (`n` circles), `S⁰ = 1₊` constant.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.17).
Catalogue: ht-con-n-fold-shifted-space-sh-n-x. -/
def sphere : ℕ → SimplexCategoryᵒᵖ ⥤ FinBasedSet
  | 0 => (Functor.const _).obj (plus 1)
  | n + 1 => (sphere n).prod' circle ⋙ smash

/-- The levelwise cospan `(Δ[1]_k, 0) ∧ A → S¹_k ∧ A ← (Δ[1]_k, 1) ∧ A` of finite based sets, in
`([k], A)`: the left `Δ[1]` is based at `0`, the right at `1`, the legs are `Δ[1] → S¹` smashed
with `A`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.21).
Catalogue: ht-con-the-space-x-built-by-homotopy-pullback-from-a-special-space. -/
def hatCospan : SimplexCategoryᵒᵖ × FinBasedSet ⥤ WalkingCospan ⥤ FinBasedSet :=
  (cospan (Functor.whiskerRight (NatTrans.prod (simplexOneToCircle 0) (𝟙 (𝟭 FinBasedSet))) smash)
    (Functor.whiskerRight (NatTrans.prod (simplexOneToCircle 1) (𝟙 (𝟭 FinBasedSet)))
      smash)).flip

/-- The copy `A → (Δ[1]_0, ε) ∧ A`, `a ↦ [v, a]`, of `A` at the vertex `v ≠ ε` in a source of the
levelwise cospan at `[0]`: `v = 1` in the left source (based at `0`), `v = 0` in the right.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.21).
Catalogue: ht-con-the-space-x-built-by-homotopy-pullback-from-a-special-space. -/
def hatVertex (A : FinBasedSet) :
    (j : WalkingPair) → (A ⟶ (hatCospan.obj (op (SimplexCategory.mk 0), A)).obj (some j))
  | .left => ObjectProperty.homMk ⟨fun a => Quot.mk _ (SimplexCategory.const _ _ 1, a),
      Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩⟩
  | .right => ObjectProperty.homMk ⟨fun a => Quot.mk _ (SimplexCategory.const _ _ 0, a),
      Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩⟩

end FinBasedSet

open FinBasedSet

/-- A Γ-space: a functor `X : FinBasedSet → TopCat` that is reduced (`X(0₊)` is a one-point
space); morphisms are natural transformations. Wider than B.20: values in all of `TopCat`,
where B.20 asks k-spaces; domain the non-skeletal `FinBasedSet`, equivalent to the printed Γ
(`restrictPrinted`; on the categories of based sets, `FinBasedSet.printedEquivalence`).
No maps are printed; all natural transformations are taken (the library's choice). (Based on
p. 755.) This is wider than the source's
Γ-k-space, in its values and in its domain. Values: `X` takes values in all of `TopCat`, while
the source asks for values in k-spaces; a Γ-space with a value that is not a k-space is a
Γ-space here and not a Γ-k-space. Domain: `Γ` here is all finite based sets (`FinBasedSet`,
neither skeletal nor small), while the source prints the based sets `n+ = {0, 1, . . . , n}`;
restriction to `FinBasedSet.Skel` is an equivalence of the categories of reduced functors, into
all spaces (`GammaSpace.restrictSkel`) and with k-space values (`GammaKSpace.restrictSkel`).
See more: Schwede, Global homotopy theory, Construction B.20.
Catalogue: ht-def-space. -/
abbrev GammaSpace : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : FinBasedSet ⥤ TopCat.{u} =>
    Nonempty (Unique (X.obj (plus 0)))

namespace GammaSpace

/-- The support filtration `X[m](A) = ⋃_{α : m₊ → A} α_*(X(m₊))`, the smallest sub-Γ-space of `X`
containing `X(m₊)`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Proposition 7.14 (iii)).
Catalogue: ht-con-filtration-of-a-space-by-cardinality-of-support. -/
def supportFiltration (X : GammaSpace.{u}) (m : ℕ) : Subfunctor (X.obj ⋙ forget TopCat) where
  obj A := ⋃ α : plus m ⟶ A, Set.range (X.obj.map α)
  map f y hy := by
    obtain ⟨α, x, rfl⟩ := Set.mem_iUnion.1 hy
    exact Set.mem_iUnion.2 ⟨α ≫ f, x, by rw [Functor.map_comp]; rfl⟩

/-- `X` has finite filtration: `X = X[m]` for some `m`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Proposition 7.14 (iii)).
Catalogue: ht-con-filtration-of-a-space-by-cardinality-of-support. -/
def HasFiniteFiltration (X : GammaSpace.{u}) : Prop :=
  ∃ m, X.supportFiltration m = ⊤

/-- The representable Γ-space `Γ^m(A) = Γ(m₊, A) ≅ Aᵐ` (discrete).
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Proposition 7.14 (iii)).
Catalogue: ht-con-representable-space-m. -/
def representable (m : ℕ) : GammaSpace.{u} :=
  ⟨{ obj A := TopCat.discrete.obj (ULift (plus m ⟶ A))
     map f := TopCat.discrete.map
      (↾fun x : ULift (plus m ⟶ _) => (⟨x.down ≫ f⟩ : ULift (plus m ⟶ _)))
     map_id _ := rfl
     map_comp _ _ := rfl },
    ⟨⟨⟨ULift.up (ObjectProperty.homMk ⟨fun _ => Pointed.point _, rfl⟩)⟩, fun f => ULift.ext _ _
      (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
        cases h : f.down.hom.toFun x with
        | none => rfl
        | some i => exact i.elim0)))⟩⟩⟩

/-- The action of `σ ∈ Σ_m` on `Γ^m` by permuting coordinates, `x ↦ x ∘ σ₊`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Proposition 7.14 (iii)).
Catalogue: ht-con-representable-space-m. -/
def representablePerm (m : ℕ) (σ : Equiv.Perm (Fin m)) : representable.{u} m ⟶ representable m :=
  ObjectProperty.homMk
    { app _ := TopCat.discrete.map (↾fun x : ULift (plus m ⟶ _) =>
        (⟨(ObjectProperty.homMk ⟨Option.map ⇑σ, rfl⟩ : plus m ⟶ plus m) ≫ x.down⟩ :
          ULift (plus m ⟶ _)))
      naturality _ _ _ := rfl }

/-- The Segal map `(p_A*, p_B*) : X(A ∨ B) → X(A) × X(B)`.
See more: Schwede, Symmetric spectra, Definition 7.15.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 18.2 (part).
Catalogue: ht-def-special-space. -/
def segalMap (X : GammaSpace.{u}) (A B : FinBasedSet) :
    X.obj.obj (wedge A B) ⟶ X.obj.obj A ⨯ X.obj.obj B :=
  prod.lift (X.obj.map (wedgeFst A B)) (X.obj.map (wedgeSnd A B))

/-- `X` is special: every Segal map `X(A ∨ B) → X(A) × X(B)` is a weak equivalence (detected on
singular complexes).
See more: Schwede, Symmetric spectra, Definition 7.15.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 18.2 (part).
Catalogue: ht-def-special-space. -/
def IsSpecial (X : GammaSpace.{u}) : Prop :=
  ∀ A B : FinBasedSet, SSet.IsWeakEquivalence (TopCat.toSSet.map (X.segalMap A B))

/-- The `n`-fold shift `sh_n X = X(Sⁿ ∧ -)`, `(sh_n X)(A) = |[k] ↦ X(Sⁿ_k ∧ A)|`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.17).
Catalogue: ht-con-n-fold-shifted-space-sh-n-x. -/
def shift (n : ℕ) (X : GammaSpace.{u}) : GammaSpace.{u} :=
  ⟨(Functor.curry.obj ((sphere n).prod (𝟭 _) ⋙ smash ⋙ X.obj)).flip ⋙
      SimplicialObject.geometricRealization, by
    have hX : ∀ B : FinBasedSet, Subsingleton B.obj.X → Nonempty (Unique (X.obj.obj B)) := by
      intro B hB
      obtain ⟨h⟩ := X.property
      let i : plus 0 ⟶ B := ObjectProperty.homMk ⟨fun _ => B.obj.point, rfl⟩
      let r : B ⟶ plus 0 := ObjectProperty.homMk ⟨fun _ => none, rfl⟩
      have hri : r ≫ i = 𝟙 B :=
        InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ => hB.elim _ _))
      refine ⟨⟨⟨X.obj.map i default⟩, fun x => ?_⟩⟩
      have e := ConcreteCategory.congr_hom (X.obj.map_comp r i) x
      rw [hri, X.obj.map_id] at e
      exact e.trans (congrArg (X.obj.map i) (h.uniq _))
    have hR : ∀ Z : SimplicialObject TopCat.{u}, (∀ k, Nonempty (Unique (Z.obj k))) →
        Nonempty (Unique (SimplicialObject.geometricRealization.obj Z)) := by
      intro Z h
      let F := (SimplexCategory.realizationBifunctor (𝟭 _)).obj Z
      have key : ∀ x : SimplicialObject.geometricRealization.obj Z,
          x = SimplicialObject.realizationιZero Z (h _).some.default := by
        intro x
        have surj : ∃ n y, coend.ι F n y = x := by
          obtain ⟨k, y, rfl⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves
            (forget TopCat) (colimit.isColimit (multispanIndexCoend F).multispan)) x
          rcases k with a | b
          · exact ⟨_, (multispanIndexCoend F).fst a y, congrArg
              (fun f => (forget TopCat).map f y)
              (colimit.w (multispanIndexCoend F).multispan (WalkingMultispan.Hom.fst a))⟩
          · exact ⟨b, y, rfl⟩
        obtain ⟨n, ⟨z, t⟩, rfl⟩ := surj
        have hc := ConcreteCategory.congr_hom (coend.condition F
          (SimplexCategory.isTerminalZero.from n)) ((h (op (SimplexCategory.mk 0))).some.default, t)
        have e1 : (coend.ι F n) (z, t) = (coend.ι F n) (Z.map
            (SimplexCategory.isTerminalZero.from n).op (h (op (SimplexCategory.mk 0))).some.default,
            t) :=
          congrArg (coend.ι F n) (Prod.ext (((h _).some.uniq _).trans ((h _).some.uniq _).symm) rfl)
        refine e1.trans (hc.trans ?_)
        exact congrArg (coend.ι F (SimplexCategory.mk 0)) (Prod.ext rfl
          (Subsingleton.elim (α := SimplexCategory.toTop.{u}.obj (SimplexCategory.mk 0)) _ _))
      exact ⟨⟨⟨_⟩, key⟩⟩
    exact hR _ fun _ => hX _ ⟨fun x y => Quot.inductionOn x fun _ => Quot.inductionOn y fun _ =>
      Quot.sound ⟨Or.inr (Subsingleton.elim (α := Option (Fin 0)) _ _),
        Or.inr (Subsingleton.elim (α := Option (Fin 0)) _ _)⟩⟩⟩

end GammaSpace

/-- The homotopy pullback (double mapping path space) of a cospan `Y → X ← Z`, functorial in maps
of cospans: `(γ, y, z) ↦ (f ∘ γ, g y, h z)`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.21).
Catalogue: ht-con-the-space-x-built-by-homotopy-pullback-from-a-special-space. -/
def TopCat.homotopyPullbackFunctor : (WalkingCospan ⥤ TopCat.{u}) ⥤ TopCat.{u} where
  obj F := TopCat.of ((F.map WalkingCospan.Hom.inl).hom.HomotopyPullback
    (F.map WalkingCospan.Hom.inr).hom)
  map η := TopCat.ofHom ⟨fun x => ⟨((η.app WalkingCospan.one).hom.comp x.1.1,
      (η.app WalkingCospan.left).hom x.1.2.1, (η.app WalkingCospan.right).hom x.1.2.2),
      (congrArg (η.app WalkingCospan.one).hom x.2.1).trans
        (congrArg (fun f => f.hom x.1.2.1) (η.naturality WalkingCospan.Hom.inl)),
      (congrArg (η.app WalkingCospan.one).hom x.2.2).trans
        (congrArg (fun f => f.hom x.1.2.2) (η.naturality WalkingCospan.Hom.inr))⟩,
    (((ContinuousMap.continuous_postcomp _).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      (((η.app _).hom.continuous.comp (continuous_fst.comp (continuous_snd.comp
        continuous_subtype_val))).prodMk ((η.app _).hom.continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))).subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

namespace GammaSpace

/-- The levelwise cospan `X((Δ[1]_k, 0) ∧ A) → X(S¹_k ∧ A) ← X((Δ[1]_k, 1) ∧ A)` of spaces, in
`([k], A)`, whose homotopy pullback is `P_k(A)`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.21).
Catalogue: ht-con-the-space-x-built-by-homotopy-pullback-from-a-special-space. -/
def hatCospan (X : GammaSpace.{u}) : SimplexCategoryᵒᵖ × FinBasedSet ⥤ WalkingCospan ⥤ TopCat.{u} :=
  FinBasedSet.hatCospan ⋙ (Functor.whiskeringRight _ _ _).obj X.obj

/-- `X̂(A) = |[k] ↦ P_k(A)|`, `P_k(A)` the homotopy pullback of
`X(Δ[1]_k ∧ A) → X(S¹_k ∧ A) ← X(Δ[1]_k ∧ A)`, the left `Δ[1]` based at `0`, the right at `1`;
reduced since `P_k(0₊)` is a homotopy pullback of points.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.21).
Catalogue: ht-con-the-space-x-built-by-homotopy-pullback-from-a-special-space. -/
def hat (X : GammaSpace.{u}) : GammaSpace.{u} :=
  ⟨(Functor.curry.obj (X.hatCospan ⋙ TopCat.homotopyPullbackFunctor)).flip ⋙
      SimplicialObject.geometricRealization, by
    have hX : ∀ B : FinBasedSet, Subsingleton B.obj.X → Nonempty (Unique (X.obj.obj B)) := by
      intro B hB
      obtain ⟨h⟩ := X.property
      let i : plus 0 ⟶ B := ObjectProperty.homMk ⟨fun _ => B.obj.point, rfl⟩
      let r : B ⟶ plus 0 := ObjectProperty.homMk ⟨fun _ => none, rfl⟩
      have hri : r ≫ i = 𝟙 B :=
        InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ => hB.elim _ _))
      refine ⟨⟨⟨X.obj.map i default⟩, fun x => ?_⟩⟩
      have e := ConcreteCategory.congr_hom (X.obj.map_comp r i) x
      rw [hri, X.obj.map_id] at e
      exact e.trans (congrArg (X.obj.map i) (h.uniq _))
    have hP : ∀ F : WalkingCospan ⥤ TopCat.{u}, (∀ j, Nonempty (Unique (F.obj j))) →
        Nonempty (Unique (TopCat.homotopyPullbackFunctor.obj F)) := by
      intro F h
      obtain ⟨h₀⟩ := h WalkingCospan.one
      obtain ⟨h₁⟩ := h WalkingCospan.left
      obtain ⟨h₂⟩ := h WalkingCospan.right
      exact ⟨⟨⟨⟨(ContinuousMap.const _ default, default, default),
        (h₀.uniq _).trans (h₀.uniq _).symm, (h₀.uniq _).trans (h₀.uniq _).symm⟩⟩,
        fun x => Subtype.ext (Prod.ext
          (ContinuousMap.ext fun _ => h₀.uniq _) (Prod.ext (h₁.uniq _) (h₂.uniq _)))⟩⟩
    have hR : ∀ Z : SimplicialObject TopCat.{u}, (∀ k, Nonempty (Unique (Z.obj k))) →
        Nonempty (Unique (SimplicialObject.geometricRealization.obj Z)) := by
      intro Z h
      let F := (SimplexCategory.realizationBifunctor (𝟭 _)).obj Z
      have key : ∀ x : SimplicialObject.geometricRealization.obj Z,
          x = SimplicialObject.realizationιZero Z (h _).some.default := by
        intro x
        have surj : ∃ n y, coend.ι F n y = x := by
          obtain ⟨k, y, rfl⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves
            (forget TopCat) (colimit.isColimit (multispanIndexCoend F).multispan)) x
          rcases k with a | b
          · exact ⟨_, (multispanIndexCoend F).fst a y, congrArg
              (fun f => (forget TopCat).map f y)
              (colimit.w (multispanIndexCoend F).multispan (WalkingMultispan.Hom.fst a))⟩
          · exact ⟨b, y, rfl⟩
        obtain ⟨n, ⟨z, t⟩, rfl⟩ := surj
        have hc := ConcreteCategory.congr_hom (coend.condition F
          (SimplexCategory.isTerminalZero.from n)) ((h (op (SimplexCategory.mk 0))).some.default, t)
        have e1 : (coend.ι F n) (z, t) = (coend.ι F n) (Z.map
            (SimplexCategory.isTerminalZero.from n).op (h (op (SimplexCategory.mk 0))).some.default,
            t) :=
          congrArg (coend.ι F n) (Prod.ext (((h _).some.uniq _).trans ((h _).some.uniq _).symm) rfl)
        refine e1.trans (hc.trans ?_)
        exact congrArg (coend.ι F (SimplexCategory.mk 0)) (Prod.ext rfl
          (Subsingleton.elim (α := SimplexCategory.toTop.{u}.obj (SimplexCategory.mk 0)) _ _))
      exact ⟨⟨⟨_⟩, key⟩⟩
    exact hR _ fun _ => hP _ fun j => hX _ (by
      rcases j with _ | _ | _ <;>
        exact ⟨fun x y => Quot.inductionOn x fun _ => Quot.inductionOn y fun _ =>
          Quot.sound ⟨Or.inr (Subsingleton.elim (α := Option (Fin 0)) _ _),
            Or.inr (Subsingleton.elim (α := Option (Fin 0)) _ _)⟩⟩)⟩

/-- The degree-`0` component `X → P_0` of a comparison `f : X → X̂`: `x ∈ X(A)` goes to
`(const, x₀, ∗) ∈ P_0(A)`, where `x₀ ∈ X((Δ[1]_0, 0) ∧ A)` is the image of `x` under the copy
`hatVertex` of `A` at the vertex `1` (`X(A)`, as `Δ[1]_0 ∧ A ≅ A`) and `∗ ∈ X((Δ[1]_0, 1) ∧ A)` is
the basepoint, the image of `x` under the constant based map `A → (Δ[1]_0, 1) ∧ A`; the path is
constant, `S¹_0 ∧ A` being a point. One factor, not the diagonal `(const, x₀, x₁)`. The source
announces `f` but prints no formula for it; this choice is the library's. Not claimed here: the
source's properties (a)–(c) of `f`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.21).
Catalogue: ht-con-the-space-x-built-by-homotopy-pullback-from-a-special-space. -/
def toHatZero (X : GammaSpace.{u}) :
    X.obj ⟶ (Functor.curry.obj (X.hatCospan ⋙ TopCat.homotopyPullbackFunctor)).flip ⋙
      (evaluation _ _).obj (op (SimplexCategory.mk 0)) :=
  have hX : ∀ {A : FinBasedSet} (C : FinBasedSet)
      (f g : A ⟶ smash.obj (circle.obj (op (SimplexCategory.mk 0)), C)) (x : X.obj.obj A),
      X.obj.map f x = X.obj.map g x := fun C f g x => by
    have hc : Subsingleton (circle.obj (op (SimplexCategory.mk 0))).obj.X :=
      ⟨fun x y => Quot.inductionOn x fun f => Quot.inductionOn y fun g => Quot.sound
        ⟨⟨_, SimplexCategory.eq_const_of_zero f⟩, ⟨_, SimplexCategory.eq_const_of_zero g⟩⟩⟩
    have hC : Subsingleton (smash.obj (circle.obj (op (SimplexCategory.mk 0)), C)).obj.X :=
      ⟨fun x y => Quot.inductionOn x fun _ => Quot.inductionOn y fun _ =>
        Quot.sound ⟨Or.inl (hc.elim _ _), Or.inl (hc.elim _ _)⟩⟩
    rw [show f = g from InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ => hC.elim _ _))]
  let r : ∀ A : FinBasedSet,
      A ⟶ (FinBasedSet.hatCospan.obj (op (SimplexCategory.mk 0), A)).obj WalkingCospan.right :=
    fun _ => ObjectProperty.homMk ⟨fun _ => Pointed.point _, rfl⟩
  { app A := (TopCat.ofHom ⟨fun x =>
        ⟨(ContinuousMap.const _ ((X.hatCospan.obj (op (SimplexCategory.mk 0), A)).map
            WalkingCospan.Hom.inl (X.obj.map (hatVertex A .left) x)),
          X.obj.map (hatVertex A .left) x, X.obj.map (r A) x),
          rfl, by
            change X.obj.map _ (X.obj.map _ x) = X.obj.map _ (X.obj.map _ x)
            simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
            exact hX A _ _ x⟩,
        ((ContinuousMap.const' (X := unitInterval)).continuous.comp
          (((X.hatCospan.obj (op (SimplexCategory.mk 0), A)).map
            WalkingCospan.Hom.inl).hom.continuous.comp
            (X.obj.map (hatVertex A .left)).hom.continuous)
          |>.prodMk ((X.obj.map (hatVertex A .left)).hom.continuous.prodMk
            (X.obj.map (r A)).hom.continuous)
          |>.subtype_mk _)⟩ :
        X.obj.obj A ⟶ TopCat.homotopyPullbackFunctor.obj
          (X.hatCospan.obj (op (SimplexCategory.mk 0), A)))
    naturality A B f := by
      ext x
      refine Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => ?_) (Prod.ext ?_ ?_))
      · change X.obj.map _ (X.obj.map _ (X.obj.map _ x)) = X.obj.map _ (X.obj.map _ (X.obj.map _ x))
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact hX B _ _ x
      · have e : f ≫ hatVertex B .left = hatVertex A .left ≫
            (FinBasedSet.hatCospan.map (Prod.mkHom (𝟙 (op (SimplexCategory.mk 0))) f)).app
              WalkingCospan.left :=
          InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ => rfl))
        have h := ConcreteCategory.congr_hom (congrArg X.obj.map e) x
        rw [Functor.map_comp] at h
        exact h.trans (ConcreteCategory.congr_hom (X.obj.map_comp _ _) x)
      · have e : f ≫ r B = r A ≫
            (FinBasedSet.hatCospan.map (Prod.mkHom (𝟙 (op (SimplexCategory.mk 0))) f)).app
              WalkingCospan.right :=
          InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ =>
            ((FinBasedSet.hatCospan.map (Prod.mkHom (𝟙 (op (SimplexCategory.mk 0))) f)).app
              WalkingCospan.right).hom.map_point.symm))
        have h := ConcreteCategory.congr_hom (congrArg X.obj.map e) x
        rw [Functor.map_comp] at h
        exact h.trans (ConcreteCategory.congr_hom (X.obj.map_comp _ _) x) }

/-- A comparison `f : X → X̂` (the library's choice; the source announces `f` but prints no
formula, see `toHatZero`): `toHatZero` followed by the vertex inclusion `P_0(A) → |P_•(A)|`, so
`x ∈ X(A)` goes to the vertex `(const, x₀, ∗)` of `X̂(A)`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered (proof of Theorem 7.21).
Catalogue: ht-con-the-space-x-built-by-homotopy-pullback-from-a-special-space. -/
def toHat (X : GammaSpace.{u}) : X ⟶ X.hat :=
  ObjectProperty.homMk <| X.toHatZero ≫
    Functor.whiskerLeft _
      { app := SimplicialObject.realizationιZero
        naturality := fun Z Z' g => by
          have e : SimplicialObject.realizationιZero Z ≫
              SimplicialObject.geometricRealization.map g =
                g.app _ ≫ SimplicialObject.realizationιZero Z' := by
            ext x
            exact ConcreteCategory.congr_hom (coend.ι_map
              ((SimplexCategory.realizationBifunctor (𝟭 _)).map g) (SimplexCategory.mk 0)) _
          exact e.symm }

end GammaSpace
