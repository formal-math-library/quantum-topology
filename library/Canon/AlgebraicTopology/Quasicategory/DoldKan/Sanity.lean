import Canon.AlgebraicTopology.Quasicategory.DoldKan
import Canon.AlgebraicTopology.Quasicategory.KanExtension.Sanity

universe v u u'

open CategoryTheory Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory

/-- `T_0` is empty (Lurie, HA Example 4.1.4.4). -/
theorem nonunitalTruncated_zero_isEmpty : IsEmpty (SemiSimplexCategory.NonunitalTruncated 0) :=
  ⟨fun x => by
    have h1 := x.property.1
    have h2 : x.obj.len ≤ 0 := by exact_mod_cast x.property.2
    omega⟩

/-- `T_1 ≅ Δ⁰`: its only object is `⦋1⦌ₛ` and the only morphism is the identity
(Lurie, HA Example 4.1.4.6). -/
theorem nonunitalTruncated_one :
    (∀ x : SemiSimplexCategory.NonunitalTruncated 1, x.obj = ⦋1⦌ₛ) ∧
      Nonempty (SemiSimplexCategory.NonunitalTruncated 1) ∧
      ∀ x y : SemiSimplexCategory.NonunitalTruncated 1, Subsingleton (x ⟶ y) := by
  have len_one : ∀ x : SemiSimplexCategory.NonunitalTruncated 1, x.obj.len = 1 := fun x => by
    have h1 := x.property.1
    have h2 : x.obj.len ≤ 1 := by exact_mod_cast x.property.2
    omega
  have key : ∀ (e : Fin 2 ↪o Fin 2) (i : Fin 2), e i = i := by
    intro e i
    have h := e.strictMono (show (0 : Fin 2) < 1 by decide)
    rw [Fin.lt_def] at h
    have h0 := (e 0).isLt
    have h1 := (e 1).isLt
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> apply Fin.ext <;> simp only [Fin.val_zero, Fin.val_one] <;> omega
  refine ⟨fun x => SemiSimplexCategory.ext (len_one x), ⟨⟨⦋1⦌ₛ, le_rfl, le_rfl⟩⟩, ?_⟩
  rintro ⟨⟨a⟩, ha⟩ ⟨⟨b⟩, hb⟩
  obtain rfl : a = 1 := len_one ⟨⟨a⟩, ha⟩
  obtain rfl : b = 1 := len_one ⟨⟨b⟩, hb⟩
  refine ⟨fun f g => ObjectProperty.hom_ext _ (SemiSimplexCategory.hom_ext ?_)⟩
  exact RelEmbedding.ext fun i => (key _ i).trans (key _ i).symm

/-- `E_0` is empty, as `T_0` is. -/
theorem monoTruncated_zero_isEmpty : IsEmpty (SimplexCategory.MonoTruncated 0) :=
  ⟨fun x => by
    have h1 := x.property.1
    have h2 : x.obj.obj.len ≤ 0 := by exact_mod_cast x.property.2
    omega⟩

/-- `E_2` has no morphism `⦋2⦌ ⟶ ⦋1⦌`: the degeneracies of `Δ` are not in `E_n`. -/
theorem monoTruncated_isEmpty_hom_two_one :
    IsEmpty ((⟨⟨⦋2⦌⟩, by simp, by simp⟩ : SimplexCategory.MonoTruncated 2) ⟶
      ⟨⟨⦋1⦌⟩, by simp, by simp⟩) :=
  ⟨fun f => by
    have hm : Mono f.hom.hom := f.hom.property
    rw [SimplexCategory.mono_iff_injective] at hm
    have := Fintype.card_le_of_injective _ hm
    simp at this⟩

/-- `D(0)` is built from `X_0`: `(0, ⦋0⦌)` lies in the indexing category. -/
theorem skeletalFiltrationIndex_zero_zero :
    SimplexCategory.skeletalFiltrationIndex.{0} (ULift.up 0, op (AsSmall.up.obj ⦋0⦌)) := by
  show ((⦋0⦌ : SimplexCategory).len : ℤ) ≤ 0
  simp

/-- The `0`-skeleton does not involve `X_1`: `(0, ⦋1⦌)` is not in the indexing category. -/
theorem not_skeletalFiltrationIndex_zero_one :
    ¬ SimplexCategory.skeletalFiltrationIndex.{0} (ULift.up 0, op (AsSmall.up.obj ⦋1⦌)) := by
  show ¬ (((⦋1⦌ : SimplexCategory).len : ℤ) ≤ 0)
  simp

/-- For `k < 0` the fibre is empty, so `D(k)` is a colimit of the empty diagram (zero). -/
theorem not_skeletalFiltrationIndex_of_neg (k : ℤ) (hk : k < 0)
    (m : (AsSmall.{0} SimplexCategory)ᵒᵖ) :
    ¬ SimplexCategory.skeletalFiltrationIndex.{0} (ULift.up k, m) := by
  intro h
  dsimp [SimplexCategory.skeletalFiltrationIndex] at h
  omega

/-- The unit of a skeletal filtration runs from the simplicial object to the filtered object:
`η` restricted to the vertex `0` of `Δ¹` is `X ∘ pr₂`, restricted to the vertex `1` it is `D ∘ pr₁`.
A right Kan extension has the opposite endpoints. -/
theorem isSkeletalFiltration_unit {C : SSet.{u}} (X : nerve (AsSmall.{u} SimplexCategory)ᵒᵖ ⟶ C)
    (D : C.FilteredObject)
    (η : Δ[1] ⊗ nerve SimplexCategory.skeletalFiltrationIndex.{u}.FullSubcategory ⟶ C)
    (h : SSet.IsSkeletalFiltration X D η) :
    SSet.stdSimplex.δ 1 ▷ _ ≫ η = snd _ _ ≫
        nerveMap (ObjectProperty.ι _ ⋙ CategoryTheory.Prod.snd _ (AsSmall.{u} SimplexCategory)ᵒᵖ)
          ≫ X ∧
      SSet.stdSimplex.δ 0 ▷ _ ≫ η = snd _ _ ≫
        nerveMap (ObjectProperty.ι _ ⋙ CategoryTheory.Prod.fst (ULift.{u} ℤ) _) ≫ D :=
  SSet.IsLeftKanExtension.unit _ _ h

/-- Satisfiability: into the terminal quasi-category `Δ⁰` every `(D, η)` is a skeletal filtration
of every simplicial object. -/
theorem isSkeletalFiltration_of_terminal (X : nerve (AsSmall.{u} SimplexCategory)ᵒᵖ ⟶ Δ[0])
    (D : SSet.FilteredObject Δ[0])
    (η : Δ[1] ⊗ nerve SimplexCategory.skeletalFiltrationIndex.{u}.FullSubcategory ⟶ Δ[0]) :
    SSet.IsSkeletalFiltration X D η :=
  SSet.isLeftKanExtension_of_terminal _ _ _ _
