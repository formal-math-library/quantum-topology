import Canon.ClassicalLanglands.DiscAroundTuple
import Canon.Lemmas.ClassicalLanglands.GraphRanges
import Mathlib.AlgebraicGeometry.Restrict

/-!
# The complement of the graphs of a tuple

The open subscheme of `X × S` on which a tuple of `S`-points of a separated `X` is missed, with
its functoriality in the test scheme and in the labels. Modifications of bundles at moving points
are isomorphisms on it.
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory

namespace ClassicalLanglands

variable {B : Scheme.{u}} {X S S' : Over B} {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]

/-- The open complement of the union of the graphs of a tuple of `S`-points of `X` in
`X × S`.

See more: zhu-intro-affine-grassmannians p.38
Convention: the union of the graphs is the support of the product of their ideals, which for a separated `X` is the union of their images. -/
def graphsComplementOpens (x : ι → (S ⟶ X)) : (pullback X.hom S.hom).Opens :=
  ⟨((graphsIdeal x).support : Set ↑(pullback X.hom S.hom))ᶜ,
    (graphsIdeal x).support.isClosed.isOpen_compl⟩

/-- The complement of the graphs as a scheme over the base. -/
def graphsComplement (x : ι → (S ⟶ X)) : Over B :=
  Over.mk ((graphsComplementOpens x).ι ≫ (X ⊗ S).hom)

/-- The inclusion of the complement of the graphs in `X × S`. -/
def graphsComplementι (x : ι → (S ⟶ X)) : graphsComplement x ⟶ X ⊗ S :=
  Over.homMk (graphsComplementOpens x).ι rfl

instance (x : ι → (S ⟶ X)) : IsOpenImmersion (graphsComplementι x).left :=
  inferInstanceAs (IsOpenImmersion (graphsComplementOpens x).ι)

instance (x : ι → (S ⟶ X)) : Mono (graphsComplementι x) :=
  have : Mono (graphsComplementι x).left := inferInstance
  Over.mono_of_mono_left _

/-- Two maps into the complement that agree in `X × S` agree. -/
@[ext]
theorem graphsComplement.hom_ext {T : Over B} {x : ι → (S ⟶ X)}
    {f g : T ⟶ graphsComplement x}
    (h : f ≫ graphsComplementι x = g ≫ graphsComplementι x) : f = g :=
  (cancel_mono _).mp h

variable [IsSeparated X.hom]

/-- A point of `X × S` is in the complement when it is on no graph. -/
theorem mem_graphsComplementOpens (x : ι → (S ⟶ X)) (y : ↑(pullback X.hom S.hom)) :
    y ∈ graphsComplementOpens x ↔
      ∀ i, y ∉ Set.range (pullback.lift (x i).left (𝟙 S.left) (by simp) :
        S.left ⟶ pullback X.hom S.hom) := by
  change y ∈ ((graphsIdeal x).support : Set ↑(pullback X.hom S.hom))ᶜ ↔ _
  simp [coe_support_graphsIdeal]

/-- A change of test scheme carries the complement of the composed tuple onto that of the
tuple. -/
theorem preimage_graphsComplementOpens (a : S' ⟶ S) (x : ι → (S ⟶ X)) :
    (X ◁ a).left ⁻¹ᵁ graphsComplementOpens x = graphsComplementOpens fun i ↦ a ≫ x i := by
  apply TopologicalSpace.Opens.ext
  change (X ◁ a).left ⁻¹' ((graphsIdeal x).support : Set ↑(pullback X.hom S.hom))ᶜ =
    ((graphsIdeal fun i ↦ a ≫ x i).support : Set ↑(pullback X.hom S'.hom))ᶜ
  rw [coe_support_graphsIdeal, coe_support_graphsIdeal, Set.preimage_compl, Set.preimage_iUnion]
  exact congrArg compl (Set.iUnion_congr fun i ↦ (range_graph_comp a (x i)).symm)

/-- The map of complements under a change of test scheme `a` that carries `x` to `x'`. -/
def graphsComplementMap (a : S' ⟶ S) (x : ι → (S ⟶ X)) (x' : ι → (S' ⟶ X))
    (h : ∀ i, x' i = a ≫ x i) : graphsComplement x' ⟶ graphsComplement x :=
  Over.homMk (IsOpenImmersion.lift (graphsComplementι x).left
      ((graphsComplementι x').left ≫ (X ◁ a).left) (by
        obtain rfl : x' = fun i ↦ a ≫ x i := funext h
        rintro _ ⟨y, rfl⟩
        refine (Set.ext_iff.mp (Scheme.Opens.range_ι (graphsComplementOpens x)) _).mpr ?_
        have hy : (graphsComplementι fun i ↦ a ≫ x i).left y ∈
            graphsComplementOpens fun i ↦ a ≫ x i := y.2
        rw [← preimage_graphsComplementOpens] at hy
        exact hy))
    (by
      change IsOpenImmersion.lift _ _ _ ≫ (graphsComplementι x).left ≫ (X ⊗ S).hom = _
      rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w]
      rfl)

@[reassoc]
theorem graphsComplementMap_ι (a : S' ⟶ S) (x : ι → (S ⟶ X)) (x' : ι → (S' ⟶ X))
    (h : ∀ i, x' i = a ≫ x i) :
    graphsComplementMap a x x' h ≫ graphsComplementι x = graphsComplementι x' ≫ X ◁ a :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

/-- Relabelling along `φ : ι → κ` gives an inclusion of the complement of `x` in the complement
of `x ∘ φ`: equality of opens when `φ` is surjective. -/
theorem graphsComplementOpens_le_comp (φ : ι → κ) (x : κ → (S ⟶ X)) :
    graphsComplementOpens x ≤ graphsComplementOpens (x ∘ φ) := fun y hy ↦ by
  rw [mem_graphsComplementOpens] at hy ⊢
  exact fun i ↦ hy (φ i)

/-- The inclusion of the complement of `x` in that of the relabelled tuple `x ∘ φ`. -/
def graphsComplementRelabel (φ : ι → κ) (x : κ → (S ⟶ X)) :
    graphsComplement x ⟶ graphsComplement (x ∘ φ) :=
  Over.homMk ((pullback X.hom S.hom).homOfLE (graphsComplementOpens_le_comp φ x)) (by
    change Scheme.homOfLE _ _ ≫ (graphsComplementOpens (x ∘ φ)).ι ≫ _ = _
    rw [Scheme.homOfLE_ι_assoc]
    rfl)

@[reassoc]
theorem graphsComplementRelabel_ι (φ : ι → κ) (x : κ → (S ⟶ X)) :
    graphsComplementRelabel φ x ≫ graphsComplementι (x ∘ φ) = graphsComplementι x :=
  Over.OverMorphism.ext (Scheme.homOfLE_ι _ (graphsComplementOpens_le_comp φ x))

/-- For a surjection `φ` the complement of the relabelled tuple is that of the tuple. -/
theorem graphsComplementOpens_comp_le (φ : ι → κ) (hφ : Function.Surjective φ)
    (x : κ → (S ⟶ X)) : graphsComplementOpens (x ∘ φ) ≤ graphsComplementOpens x := fun y hy ↦ by
  rw [mem_graphsComplementOpens] at hy ⊢
  intro j
  obtain ⟨i, rfl⟩ := hφ j
  exact hy i

/-- The map from the complement of the relabelled tuple to that of the tuple, for a surjective
relabelling. -/
def graphsComplementUnlabel (φ : ι → κ) (hφ : Function.Surjective φ) (x : κ → (S ⟶ X)) :
    graphsComplement (x ∘ φ) ⟶ graphsComplement x :=
  Over.homMk ((pullback X.hom S.hom).homOfLE (graphsComplementOpens_comp_le φ hφ x)) (by
    change Scheme.homOfLE _ _ ≫ (graphsComplementOpens x).ι ≫ _ = _
    rw [Scheme.homOfLE_ι_assoc]
    rfl)

@[reassoc]
theorem graphsComplementUnlabel_ι (φ : ι → κ) (hφ : Function.Surjective φ)
    (x : κ → (S ⟶ X)) :
    graphsComplementUnlabel φ hφ x ≫ graphsComplementι x = graphsComplementι (x ∘ φ) :=
  Over.OverMorphism.ext (Scheme.homOfLE_ι _ (graphsComplementOpens_comp_le φ hφ x))

end ClassicalLanglands
