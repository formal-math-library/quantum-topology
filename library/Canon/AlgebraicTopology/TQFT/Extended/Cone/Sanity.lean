import Canon.AlgebraicTopology.TQFT.Extended.Cone
import Canon.Lemmas.ComplementaryLemmas.TowerLimit.Tower
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Canon.AlgebraicTopology.TQFT.Reflection.Basic
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Canon.Geometry.Manifold.Bordism.Collar

open CategoryTheory MonoidalCategory Limits Opposite

universe v u v₁ v₂ u₁ u₂

namespace CategoryTheory.MonoidalCone

/-- `Cn(𝟭_Type)` has a 1-morphism `PUnit → PEmpty` (parameter `PEmpty`), though `Type` has no
map `PUnit → PEmpty`: the parameter `c` is part of a 1-morphism. -/
theorem nonempty_hom_punit_pempty : Nonempty (Hom (𝟭 (Type)) PUnit PEmpty) :=
  ⟨⟨PEmpty, TypeCat.ofHom fun p : PEmpty × PUnit => p.1⟩⟩

/-- `Cn(𝟭_Type)` has a 1-morphism `PEmpty → PUnit`: `η` goes from `f(c) ⊗ X` to `Y`, and a map
`PUnit → c × PEmpty` would not exist. -/
theorem nonempty_hom_pempty_punit : Nonempty (Hom (𝟭 (Type)) PEmpty PUnit) :=
  ⟨⟨PUnit, TypeCat.ofHom fun _ => PUnit.unit⟩⟩

/-- Two 1-morphisms `(PUnit, const true)`, `(PUnit, const false) : PUnit → Bool` of `Cn(𝟭_Type)`
have no 2-morphism between them: a 2-morphism must be compatible with the maps `η`. -/
theorem isEmpty_hom₂_true_false :
    IsEmpty ((⟨PUnit, TypeCat.ofHom fun _ => true⟩ : Hom (𝟭 (Type)) PUnit Bool) ⟶
      ⟨PUnit, TypeCat.ofHom fun _ => false⟩) :=
  ⟨fun φ => by
    have h := congrArg (fun g : PUnit ⊗ PUnit ⟶ Bool => g (PUnit.unit, PUnit.unit)) φ.w
    exact Bool.false_ne_true h⟩

/-- Composition in `Cn(𝟭_Type)`: `(c', η') ∘ (c, η)` has parameter `c' × c` and sends
`((c', c), x)` to `η'(c', η(c, x))`. -/
theorem comp_hom_apply {X Y Z : Type} (a : Hom (𝟭 (Type)) X Y) (b : Hom (𝟭 (Type)) Y Z)
    (cb : b.obj) (ca : a.obj) (x : X) :
    (a.comp b).hom ((cb, ca), x) = b.hom (cb, a.hom (ca, x)) :=
  rfl

/-- The canonical functor `Type → Cn(𝟭_Type)` sends `g` to `(PUnit, (∗, x) ↦ g x)`. -/
theorem ofHom_hom_apply {X Y : Type} (g : X ⟶ Y) (x : X) :
    (ofHom (𝟭 (Type)) g).hom (PUnit.unit, x) = g x :=
  rfl

/-- The canonical functor `Type → Cn(𝟭_Type)` respects composition on underlying maps. -/
theorem ofHom_comp_hom_apply {X Y Z : Type} (g : X ⟶ Y) (h : Y ⟶ Z) (x : X) :
    ((ofHom (𝟭 (Type)) g).comp (ofHom (𝟭 (Type)) h)).hom ((PUnit.unit, PUnit.unit), x) =
      (ofHom (𝟭 (Type)) (g ≫ h)).hom (PUnit.unit, x) :=
  rfl

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  (f : C ⥤ D) [f.Braided]

/-- For every symmetric monoidal `f`, the canonical functor `D → Cn(f)` respects composition up to
an invertible 2-morphism: `ofHom (g ≫ h) ≅ ofHom h ∘ ofHom g`. -/
theorem nonempty_ofHom_comp_iso {X Y Z : D} (g : X ⟶ Y) (h : Y ⟶ Z) :
    Nonempty (ofHom f (g ≫ h) ≅ (ofHom f g).comp (ofHom f h)) :=
  ⟨(ofHomPseudofunctor f).mapComp g.toLoc h.toLoc⟩

/-- For every symmetric monoidal `f`, `ofHom (𝟙 X)` is a left unit for composition in `Cn(f)` up
to an invertible 2-morphism: `a ∘ ofHom (𝟙 X) ≅ a`. -/
theorem nonempty_ofHom_id_comp_iso {X Y : D} (a : Hom f X Y) :
    Nonempty ((ofHom f (𝟙 X)).comp a ≅ a) :=
  ⟨Bicategory.leftUnitor (B := MonoidalCone f) (a := X) (b := Y) a⟩

end General

section DiscretePUnit

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- `Ω(B C) ≃ C` in the truncation: for the target `D = Discrete PUnit`, each hom-category
`Map_{Cn(f)}(X, Y)` is equivalent to `C` by `(c, η) ↦ c` (Lurie, Remark 4.3.18 (ii)). -/
theorem exists_hom_equivalence_of_discrete_punit (f : C ⥤ Discrete PUnit.{u₂ + 1}) [f.Braided]
    (X Y : Discrete PUnit.{u₂ + 1}) :
    ∃ E : Hom f X Y ≌ C, ∀ a : Hom f X Y, E.functor.obj a = a.obj :=
  ⟨Equivalence.mk
    { obj := fun a => a.obj
      map := fun φ => φ.map }
    { obj := fun c => ⟨c, ⟨⟨Subsingleton.elim _ _⟩⟩⟩
      map := fun φ => ⟨φ, Subsingleton.elim _ _⟩ }
    (NatIso.ofComponents (fun a => Hom₂.isoMk (Iso.refl a.obj) (Subsingleton.elim _ _))
      (fun φ => Hom₂.ext (by
        show φ.map ≫ 𝟙 _ = 𝟙 _ ≫ φ.map
        rw [Category.comp_id, Category.id_comp])))
    (NatIso.ofComponents (fun c => Iso.refl c)
      (fun φ => by
        show (φ ≫ 𝟙 _ : _ ⟶ _) = 𝟙 _ ≫ φ
        rw [Category.comp_id, Category.id_comp])),
    fun _ => rfl⟩

end DiscretePUnit

end CategoryTheory.MonoidalCone

namespace CategoryTheory.Theta

variable {n : ℕ} {N : Type*} [Category N] {M : ℕ → Type u} [∀ k, Category.{u} (M k)]
  (j : (ZeroPointed n)ᵒᵖ ⥤ N) (P : ∀ k, N ⥤ M k) (E : ∀ k, ObjectProperty (M k))
  (F : ∀ k, (E k).FullSubcategory ⥤ TopCat.{u})
  (r : ∀ k, geometricTangleEnrichment j (P (k + 1)) (E (k + 1)) (F (k + 1)) ⟶
    geometricTangleEnrichment j (P k) (E k) (F k))

/-- `Bordᶠʳ_n(X)` maps to every stage `Tangᶠʳ_{n⊂n+k}(B^k X)` of the tower, compatibly with the
restrictions up to homotopy, and every family of maps to the stages that is compatible up to
homotopy comes from a map to `Bordᶠʳ_n(X)`. -/
theorem exists_framedBordismEnrichment_projections :
    ∃ π : ∀ k, framedBordismEnrichment j P E F r ⟶ geometricTangleEnrichment j (P k) (E k) (F k),
      (∀ k T, ContinuousMap.Homotopic ((π (k + 1) ≫ r k).app T).hom ((π k).app T).hom) ∧
        ∀ (T : (ZeroPointed n)ᵒᵖ) (Y : Type u) [TopologicalSpace Y]
          (g : ∀ k, C(Y, (geometricTangleEnrichment j (P k) (E k) (F k)).obj T)),
          (∀ k, ContinuousMap.Homotopic (((r k).app T).hom.comp (g (k + 1))) (g k)) →
            ∃ h : C(Y, (framedBordismEnrichment j P E F r).obj T),
              ∀ k, ((π k).app T).hom.comp h = g k := by
  refine ⟨fun k =>
    { app := fun _ => TopCat.ofHom ⟨fun p => p.pt k, ComplementaryLemmas.continuous_homotopyLimit_pt _⟩
      naturality := fun _ _ _ => rfl },
    fun k _ => ⟨⟨⟨fun q => q.2.path (.down k) q.1,
      (ComplementaryLemmas.continuous_homotopyLimit_path _).comp continuous_swap⟩,
        fun p => (p.path (.down k)).source, fun p => (p.path (.down k)).target⟩⟩,
    fun T Y _ g hg => ?_⟩
  let H := fun k => (hg k).some
  exact ⟨⟨fun y => ⟨fun k => g k y, fun
    | _, _, .down k => ⟨⟨fun t => H k (t, y), (H k).continuous.comp (.prodMk_left y)⟩,
      (H k).apply_zero y, (H k).apply_one y⟩⟩,
    ComplementaryLemmas.continuous_homotopyLimit (fun k => (g k).continuous) fun
      | _, _, .down k => (H k).continuous.comp continuous_swap⟩, fun _ => rfl⟩

/-- `Bordᶠʳ_n(X)` depends on the spaces of the tower up to homotopy only: if the stages are
contractible at a cell, so is its value there. -/
theorem contractibleSpace_framedBordismEnrichment (T : (ZeroPointed n)ᵒᵖ)
    (h : ∀ k, ContractibleSpace ((geometricTangleEnrichment j (P k) (E k) (F k)).obj T)) :
    ContractibleSpace ((framedBordismEnrichment j P E F r).obj T) :=
  have : ∀ k : ComplementaryLemmas.TowerGraph, ContractibleSpace ((ComplementaryLemmas.towerDiagramAt
    (X := fun k => geometricTangleEnrichment j (P k) (E k) (F k)) r T).obj k) := h
  ComplementaryLemmas.contractibleSpace_homotopyLimit

/-- When the restrictions are homotopy equivalences at a cell, as for `X` with adjoints and duals,
the value of `Bordᶠʳ_n(X)` there is that of the stage `0`. -/
theorem nonempty_framedBordismEnrichment_homotopyEquiv (T : (ZeroPointed n)ᵒᵖ)
    (h : ∀ k, ContinuousMap.IsHomotopyEquiv ((r k).app T).hom) :
    Nonempty (ContinuousMap.HomotopyEquiv ((framedBordismEnrichment j P E F r).obj T)
      ((geometricTangleEnrichment j (P 0) (E 0) (F 0)).obj T)) := by
  obtain ⟨g, h₁, h₂⟩ := @ComplementaryLemmas.isHomotopyEquiv_homotopyLimit_projection
    (inferInstanceAs (Quiver ComplementaryLemmas.TowerGraph))
    (fun a b => ⟨fun | .down _, .down _ => rfl⟩) .down (fun | _, _, .down _ => rfl)
    (ComplementaryLemmas.towerDiagramAt
      (X := fun k => geometricTangleEnrichment j (P k) (E k) (F k)) r T) h
  exact ⟨⟨_, g, h₁, h₂⟩⟩

end CategoryTheory.Theta

namespace CategoryTheory.MonoidalCone

/-- The 1-morphism `Bool → Bool` of the cone `Cn(𝟭_Type)` with parameter object `c = Bool` and
`η : c × Bool → Bool`, `(c, x) ↦ c xor x`: the Bool-parametrised family of bit flips.
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
def xorHom_prepWitness : Hom (𝟭 (Type)) Bool Bool :=
  ⟨Bool, TypeCat.ofHom fun p : Bool × Bool => xor p.1 p.2⟩

/-- The 1-morphism `Bool → Bool` of `Cn(𝟭_Type)` with parameter `Bool` and
`η : (c, x) ↦ (not c) xor x`.
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
def notXorHom_prepWitness : Hom (𝟭 (Type)) Bool Bool :=
  ⟨Bool, TypeCat.ofHom fun p : Bool × Bool => xor (!p.1) p.2⟩

/-- The 2-morphism `xorHom → notXorHom` of `Cn(𝟭_Type)` given by the parameter map
`φ = not : Bool → Bool`, which is not an identity: `η' ∘ (φ × Bool) = η`.
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
def notHom₂_prepWitness : Hom₂ xorHom_prepWitness notXorHom_prepWitness where
  map := TypeCat.ofHom fun b : Bool => !b
  w := by
    ext ⟨c, x⟩
    change Bool at c
    show xor (!!c) x = xor c x
    cases c <;> rfl

/-- The parameter map of `notHom₂_prepWitness` is not the identity of `Bool`. -/
theorem notHom₂_prepWitness_map_true : notHom₂_prepWitness.map true = false :=
  rfl

/-- The canonical functor `D → Cn(f)` is defined on every morphism of `D`, not only on the
invertible ones: for `D = Type` (not a groupoid) and `f = 𝟭`, it sends `g` to `ofHom g`. Catches a
canonical functor defined only when `D` is a groupoid.
Catalogue: qt-con-canonical-functor-d-cn-f. -/
theorem ofHomPseudofunctor_map_eq {X Y : Type} (g : X ⟶ Y) :
    (ofHomPseudofunctor (𝟭 (Type))).map g.toLoc = ofHom (𝟭 (Type)) g :=
  rfl

end CategoryTheory.MonoidalCone

namespace CategoryTheory

/-- Agreement for the delooping `B ⊣ Ω`: Mathlib's `MonoidalSingleObj D` is a bicategory with a
single object `star`, its loop category `Ω B D = EndMonoidal star` is equivalent to `D`
(`endMonoidalStarFunctorEquivalence`), and composition of loops is the tensor product of `D`.
Catalogue: qt-con-delooping-equivalence-between-monoidal-n-1-categories-and-po. -/
theorem monoidalSingleObj_agreement (D : Type u) [Category.{v} D] [MonoidalCategory D] :
    (∀ x : MonoidalSingleObj D, x = MonoidalSingleObj.star D) ∧
      Nonempty (EndMonoidal (MonoidalSingleObj.star D) ≌ D) ∧
      ∀ X Y : D, @CategoryStruct.comp (MonoidalSingleObj D) _ (MonoidalSingleObj.star D)
        (MonoidalSingleObj.star D) (MonoidalSingleObj.star D) X Y = X ⊗ Y :=
  ⟨fun _ => rfl, ⟨MonoidalSingleObj.endMonoidalStarFunctorEquivalence D⟩, fun _ _ => rfl⟩

/-- Agreement for the notation `k, hₙ, oₙ`: the Lie algebra `GroupLieAlgebra I K` of a Lie group
`K` is its tangent space at the identity.
Catalogue: qt-not-notation-for-lie-algebras-k-hn-on. -/
theorem groupLieAlgebra_agreement {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*}
    [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (I : ModelWithCorners 𝕜 E H) (K : Type*) [TopologicalSpace K] [ChartedSpace H K] [Group K] :
    GroupLieAlgebra I K = TangentSpace I (1 : K) :=
  rfl

end CategoryTheory
