/-
Extending homotopies into a Kan fibration.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne

/-!
# Homotopies into a Kan fibration

* `SSet.exists_extend`: extension along the pushout-product of a monomorphism and an anodyne
  extension.
* `SSet.exists_lift_homotopy₀`, `SSet.exists_lift_homotopy₁`: lifting of a homotopy from either
  end, relative to a subcomplex.
* `SSet.exists_homotopy_ends₀`, `SSet.exists_homotopy_ends₁`, `SSet.exists_homotopy_trans`:
  comparison and composition of homotopies over the base, relative to a subcomplex.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen

namespace SSet

variable {X Y E B : SSet.{u}} {p : E ⟶ B}

theorem exists_extend (A : X.Subcomplex) (C : Y.Subcomplex) (hC : anodyneExtensions C.ι)
    [Fibration p] (f : X ⊗ (C : SSet) ⟶ E) (g : (A : SSet) ⊗ Y ⟶ E) (b : X ⊗ Y ⟶ B)
    (hfg : A.ι ▷ (C : SSet) ≫ f = (A : SSet) ◁ C.ι ≫ g) (hf : f ≫ p = X ◁ C.ι ≫ b)
    (hg : g ≫ p = A.ι ▷ Y ≫ b) :
    ∃ F : X ⊗ Y ⟶ E, X ◁ C.ι ≫ F = f ∧ A.ι ▷ Y ≫ F = g ∧ F ≫ p = b := by
  have sq : CommSq ((Subcomplex.unionProd.isPushout A C).desc f g hfg) (A.unionProd C).ι p b := by
    refine ⟨(Subcomplex.unionProd.isPushout A C).hom_ext ?_ ?_⟩ <;> simp [hf, hg]
  have := anodyneExtensions_unionProd_ι A C hC p (mem_fibrations p)
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← Subcomplex.unionProd.ι₁_ι A C, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  · rw [← Subcomplex.unionProd.ι₂_ι A C, Category.assoc, sq.fac_left, IsPushout.inr_desc]

theorem horn_one_eq_ofSimplex (i : Fin 2) :
    Λ[1, i] = Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.{u}.symm i) := by
  ext ⟨⟨m⟩⟩ x
  constructor
  · intro hx
    obtain ⟨j, hj, hjx⟩ := (mem_horn_iff_notMem_range x i).1 hx
    rw [Subcomplex.mem_ofSimplex_obj_iff]
    refine ⟨SimplexCategory.const _ _ 0, ?_⟩
    ext k
    have : x k ≠ j := fun h => hjx ⟨k, h⟩
    change (i : ℕ) = (x k : Fin 2).val
    have := Fin.val_ne_iff.2 this
    have := Fin.val_ne_iff.2 hj
    omega
  · intro hx
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hx
    obtain ⟨f, rfl⟩ := hx
    rw [mem_horn_iff_notMem_range]
    refine ⟨i.rev, by fin_cases i <;> decide, ?_⟩
    rintro ⟨k, hk⟩
    change i = i.rev at hk
    fin_cases i <;> exact absurd hk (by decide)

theorem anodyneExtensions_const_zero :
    anodyneExtensions (Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))).ι := by
  rw [← horn_one_eq_ofSimplex]
  exact anodyneExtensions.horn_ι 0

theorem anodyneExtensions_const_one :
    anodyneExtensions (Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))).ι := by
  rw [← horn_one_eq_ofSimplex]
  exact anodyneExtensions.horn_ι 1

theorem exists_lift_vertex (A : X.Subcomplex) [Fibration p] (v : Δ[1] _⦋0⦌)
    (hv : anodyneExtensions (Subcomplex.ofSimplex v).ι)
    (a : X ⟶ E) (g : (A : SSet) ⊗ Δ[1] ⟶ E) (b : X ⊗ Δ[1] ⟶ B)
    (hga : lift (𝟙 _) (const v) ≫ g = A.ι ≫ a) (hab : lift (𝟙 X) (const v) ≫ b = a ≫ p)
    (hgb : g ≫ p = A.ι ▷ Δ[1] ≫ b) :
    ∃ H : X ⊗ Δ[1] ⟶ E,
      lift (𝟙 X) (const v) ≫ H = a ∧ A.ι ▷ Δ[1] ≫ H = g ∧ H ≫ p = b := by
  have key : ∀ Z : SSet.{u}, Z ◁ (Subcomplex.ofSimplex v).ι = fst _ _ ≫ lift (𝟙 Z) (const v) := by
    intro Z
    rw [Subcomplex.ofSimplex_ι]
    ext1 <;> simp [comp_const]
  obtain ⟨H, h₁, h₂, h₃⟩ := exists_extend A _ hv (fst _ _ ≫ a) g b
    (by rw [key, Category.assoc, hga, whiskerRight_fst_assoc])
    (by rw [key, Category.assoc, Category.assoc, hab]) hgb
  refine ⟨H, ?_, h₂, h₃⟩
  rw [key, Category.assoc] at h₁
  let v' : (Subcomplex.ofSimplex v : SSet.{u}) _⦋0⦌ := ⟨v, Subcomplex.mem_ofSimplex_obj v⟩
  have := lift (𝟙 X) (const v') ≫= h₁
  simpa using this

theorem exists_lift_homotopy₀ (A : X.Subcomplex) [Fibration p] (a : X ⟶ E)
    (g : (A : SSet) ⊗ Δ[1] ⟶ E) (b : X ⊗ Δ[1] ⟶ B) (hga : ι₀ ≫ g = A.ι ≫ a)
    (hab : ι₀ ≫ b = a ≫ p) (hgb : g ≫ p = A.ι ▷ Δ[1] ≫ b) :
    ∃ H : X ⊗ Δ[1] ⟶ E, ι₀ ≫ H = a ∧ A.ι ▷ Δ[1] ≫ H = g ∧ H ≫ p = b :=
  exists_lift_vertex A _ anodyneExtensions_const_zero a g b hga hab hgb

theorem exists_lift_homotopy₁ (A : X.Subcomplex) [Fibration p] (a : X ⟶ E)
    (g : (A : SSet) ⊗ Δ[1] ⟶ E) (b : X ⊗ Δ[1] ⟶ B) (hga : ι₁ ≫ g = A.ι ≫ a)
    (hab : ι₁ ≫ b = a ≫ p) (hgb : g ≫ p = A.ι ▷ Δ[1] ≫ b) :
    ∃ H : X ⊗ Δ[1] ⟶ E, ι₁ ≫ H = a ∧ A.ι ▷ Δ[1] ≫ H = g ∧ H ≫ p = b :=
  exists_lift_vertex A _ anodyneExtensions_const_one a g b hga hab hgb

theorem whiskerLeft_δ_one_eq (X : SSet.{u}) :
    X ◁ stdSimplex.δ (1 : Fin 2) = fst X Δ[0] ≫ ι₀ := by
  rw [stdSimplex.δ_one_eq_const]
  ext1 <;> simp [ι₀, comp_const]

theorem whiskerLeft_δ_zero_eq (X : SSet.{u}) :
    X ◁ stdSimplex.δ (0 : Fin 2) = fst X Δ[0] ≫ ι₁ := by
  rw [stdSimplex.δ_zero_eq_const]
  ext1 <;> simp [ι₁, comp_const]

theorem ι₀_whiskerLeft_δ (X : SSet.{u}) (j : Fin 3) :
    ι₀ ≫ X ◁ stdSimplex.δ j = lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm (j.succAbove 0))) := by
  ext1
  · simp
  · rw [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, lift_snd, const_comp]
    congr 1

theorem ι₁_whiskerLeft_δ (X : SSet.{u}) (j : Fin 3) :
    ι₁ ≫ X ◁ stdSimplex.δ j = lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm (j.succAbove 1))) := by
  ext1
  · simp
  · rw [Category.assoc, whiskerLeft_snd, ι₁_snd_assoc, lift_snd, const_comp]
    congr 1

theorem stdSimplex_δ_comp_σ_zero :
    stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
  stdSimplex.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)

theorem stdSimplex_δ_comp_σ_one :
    stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
  stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)

theorem stdSimplex_δ_two_comp_σ_one :
    stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))

theorem stdSimplex_δ_one_comp_σ_zero :
    stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2))

theorem stdSimplex_δ_one_comp_σ_one :
    stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))

theorem stdSimplex_δ_zero_comp_σ_zero :
    stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  stdSimplex.δ_comp_σ_self (i := (0 : Fin 2))

theorem whiskerLeft_σ_δ_zero (X : SSet.{u}) :
    X ◁ (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2)) = fst X Δ[1] ≫ ι₁ := by
  rw [whiskerLeft_comp, whiskerLeft_δ_zero_eq, whiskerLeft_fst_assoc]

theorem whiskerLeft_σ_δ_one (X : SSet.{u}) :
    X ◁ (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2)) = fst X Δ[1] ≫ ι₀ := by
  rw [whiskerLeft_comp, whiskerLeft_δ_one_eq, whiskerLeft_fst_assoc]

theorem isPushout_whiskerLeft {Z P Q W : SSet.{u}} {a : Z ⟶ P} {b : Z ⟶ Q} {c : P ⟶ W}
    {d : Q ⟶ W} (h : IsPushout a b c d) (X : SSet.{u}) :
    IsPushout (X ◁ a) (X ◁ b) (X ◁ c) (X ◁ d) :=
  h.map (tensorLeft X)

theorem exists_fill {Q Z : SSet.{u}} {C : Q.Subcomplex} (hC : anodyneExtensions C.ι)
    {v v' : Z ⟶ Δ[1]} {e e' : Δ[1] ⟶ (C : SSet)} (hP : IsPushout v v' e e') (s : Q ⟶ Δ[1])
    (A : X.Subcomplex) [Fibration p] (H H' : X ⊗ Δ[1] ⟶ E)
    (hv : X ◁ v ≫ H = X ◁ v' ≫ H') (he : e ≫ C.ι ≫ s = 𝟙 _)
    (hA : A.ι ▷ Δ[1] ≫ H' = (A : SSet) ◁ (e' ≫ C.ι ≫ s) ≫ A.ι ▷ Δ[1] ≫ H)
    (hB : H' ≫ p = X ◁ (e' ≫ C.ι ≫ s) ≫ H ≫ p) :
    ∃ F : X ⊗ Q ⟶ E, X ◁ (e ≫ C.ι) ≫ F = H ∧ X ◁ (e' ≫ C.ι) ≫ F = H' ∧
      A.ι ▷ Q ≫ F = (A : SSet) ◁ s ≫ A.ι ▷ Δ[1] ≫ H ∧ F ≫ p = X ◁ s ≫ H ≫ p := by
  obtain ⟨f, f₁, f₂⟩ := (isPushout_whiskerLeft hP X).exists_desc H H' hv
  have he' : ∀ W : SSet.{u}, W ◁ e ≫ W ◁ C.ι ≫ W ◁ s = 𝟙 _ := fun W => by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, he, whiskerLeft_id]
  obtain ⟨F, hF₁, hF₂, hF₃⟩ := exists_extend A C hC f ((A : SSet) ◁ s ≫ A.ι ▷ Δ[1] ≫ H)
    (X ◁ s ≫ H ≫ p)
    (by
      apply (isPushout_whiskerLeft hP (A : SSet)).hom_ext
      · rw [whisker_exchange_assoc, f₁, reassoc_of% (he' (A : SSet))]
      · rw [whisker_exchange_assoc, f₂, hA]
        simp only [whiskerLeft_comp, Category.assoc])
    (by
      apply (isPushout_whiskerLeft hP X).hom_ext
      · rw [reassoc_of% f₁, reassoc_of% (he' X)]
      · rw [reassoc_of% f₂, hB]
        simp only [whiskerLeft_comp, Category.assoc])
    (by simp only [Category.assoc, whisker_exchange_assoc])
  exact ⟨F, by rw [whiskerLeft_comp, Category.assoc, hF₁, f₁],
    by rw [whiskerLeft_comp, Category.assoc, hF₁, f₂], hF₂, hF₃⟩

/-- Two homotopies with the same start which agree on `A` and have the same projection have
ends that are homotopic relative to `A`, over the base. -/
theorem exists_homotopy_ends₁ (A : X.Subcomplex) [Fibration p] (H H' : X ⊗ Δ[1] ⟶ E)
    (h₀ : ι₀ ≫ H = ι₀ ≫ H') (hA : A.ι ▷ Δ[1] ≫ H = A.ι ▷ Δ[1] ≫ H')
    (hB : H ≫ p = H' ≫ p) :
    ∃ K : X ⊗ Δ[1] ⟶ E, ι₀ ≫ K = ι₁ ≫ H ∧ ι₁ ≫ K = ι₁ ≫ H' ∧
      A.ι ▷ Δ[1] ≫ K = fst _ _ ≫ A.ι ≫ ι₁ ≫ H ∧ K ≫ p = fst _ _ ≫ ι₁ ≫ H ≫ p := by
  have e : horn₂₀.ι₀₁.{u} ≫ Λ[2, 0].ι ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
    (horn.ι_ι_assoc _ _ _ _).trans stdSimplex_δ_two_comp_σ_one
  have e' : horn₂₀.ι₀₂.{u} ≫ Λ[2, 0].ι ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
    (horn.ι_ι_assoc _ _ _ _).trans stdSimplex_δ_one_comp_σ_one
  obtain ⟨F, h₁, h₂, h₃, h₄⟩ := exists_fill (C := Λ[2, 0]) (anodyneExtensions.horn_ι _) horn₂₀.isPushout
    (stdSimplex.σ (1 : Fin 2)) A H H'
    (by rw [whiskerLeft_δ_one_eq, Category.assoc, Category.assoc, h₀]) e
    (by rw [e', whiskerLeft_id, Category.id_comp, hA])
    (by rw [e', whiskerLeft_id, Category.id_comp, hB])
  rw [horn.ι_ι] at h₁ h₂
  refine ⟨X ◁ stdSimplex.δ 0 ≫ F, ?_, ?_, ?_, ?_⟩
  · rw [← h₁]
    simp only [← Category.assoc, ι₀_whiskerLeft_δ, ι₁_whiskerLeft_δ]
    rfl
  · rw [← h₂]
    simp only [← Category.assoc, ι₁_whiskerLeft_δ]
    rfl
  · rw [← whisker_exchange_assoc, h₃, ← whiskerLeft_comp_assoc, stdSimplex_δ_comp_σ_one,
      whiskerLeft_σ_δ_zero, Category.assoc, ι₁_comp_assoc]
  · rw [Category.assoc, h₄, ← whiskerLeft_comp_assoc, stdSimplex_δ_comp_σ_one,
      whiskerLeft_σ_δ_zero, Category.assoc]

/-- Two homotopies with the same end which agree on `A` and have the same projection have
starts that are homotopic relative to `A`, over the base. -/
theorem exists_homotopy_ends₀ (A : X.Subcomplex) [Fibration p] (H H' : X ⊗ Δ[1] ⟶ E)
    (h₁ : ι₁ ≫ H = ι₁ ≫ H') (hA : A.ι ▷ Δ[1] ≫ H = A.ι ▷ Δ[1] ≫ H')
    (hB : H ≫ p = H' ≫ p) :
    ∃ K : X ⊗ Δ[1] ⟶ E, ι₀ ≫ K = ι₀ ≫ H ∧ ι₁ ≫ K = ι₀ ≫ H' ∧
      A.ι ▷ Δ[1] ≫ K = fst _ _ ≫ A.ι ≫ ι₀ ≫ H ∧ K ≫ p = fst _ _ ≫ ι₀ ≫ H ≫ p := by
  have e : horn₂₂.ι₀₂.{u} ≫ Λ[2, 2].ι ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
    (horn.ι_ι_assoc _ _ _ _).trans stdSimplex_δ_one_comp_σ_zero
  have e' : horn₂₂.ι₁₂.{u} ≫ Λ[2, 2].ι ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
    (horn.ι_ι_assoc _ _ _ _).trans stdSimplex_δ_zero_comp_σ_zero
  obtain ⟨F, h₂, h₂', h₃, h₄⟩ := exists_fill (C := Λ[2, 2]) (anodyneExtensions.horn_ι _) horn₂₂.isPushout
    (stdSimplex.σ (0 : Fin 2)) A H H'
    (by rw [whiskerLeft_δ_zero_eq, Category.assoc, Category.assoc, h₁]) e
    (by rw [e', whiskerLeft_id, Category.id_comp, hA])
    (by rw [e', whiskerLeft_id, Category.id_comp, hB])
  rw [horn.ι_ι] at h₂ h₂'
  refine ⟨X ◁ stdSimplex.δ 2 ≫ F, ?_, ?_, ?_, ?_⟩
  · rw [← h₂]
    simp only [← Category.assoc, ι₀_whiskerLeft_δ]
    rfl
  · rw [← h₂']
    simp only [← Category.assoc, ι₀_whiskerLeft_δ, ι₁_whiskerLeft_δ]
    rfl
  · rw [← whisker_exchange_assoc, h₃, ← whiskerLeft_comp_assoc, stdSimplex_δ_comp_σ_zero,
      whiskerLeft_σ_δ_one, Category.assoc, ι₀_comp_assoc]
  · rw [Category.assoc, h₄, ← whiskerLeft_comp_assoc, stdSimplex_δ_comp_σ_zero,
      whiskerLeft_σ_δ_one, Category.assoc]

/-- A homotopy can be followed by a homotopy that is constant on `A` and over the base, without
changing its restriction to `A` or its projection. -/
theorem exists_homotopy_trans (A : X.Subcomplex) [Fibration p] (H K : X ⊗ Δ[1] ⟶ E)
    (h : ι₁ ≫ H = ι₀ ≫ K) (hA : A.ι ▷ Δ[1] ≫ K = fst _ _ ≫ A.ι ≫ ι₁ ≫ H)
    (hB : K ≫ p = fst _ _ ≫ ι₁ ≫ H ≫ p) :
    ∃ L : X ⊗ Δ[1] ⟶ E, ι₀ ≫ L = ι₀ ≫ H ∧ ι₁ ≫ L = ι₁ ≫ K ∧
      A.ι ▷ Δ[1] ≫ L = A.ι ▷ Δ[1] ≫ H ∧ L ≫ p = H ≫ p := by
  have e : horn₂₁.ι₀₁.{u} ≫ Λ[2, 1].ι ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
    (horn.ι_ι_assoc _ _ _ _).trans stdSimplex_δ_two_comp_σ_one
  have e' : horn₂₁.ι₁₂.{u} ≫ Λ[2, 1].ι ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
    (horn.ι_ι_assoc _ _ _ _).trans stdSimplex_δ_comp_σ_one
  obtain ⟨F, h₁, h₂, h₃, h₄⟩ := exists_fill (C := Λ[2, 1]) (anodyneExtensions.horn_ι _) horn₂₁.isPushout
    (stdSimplex.σ (1 : Fin 2)) A H K
    (by rw [whiskerLeft_δ_zero_eq, whiskerLeft_δ_one_eq, Category.assoc, Category.assoc, h]) e
    (by rw [e', whiskerLeft_σ_δ_zero, Category.assoc, hA, ι₁_comp_assoc])
    (by rw [e', whiskerLeft_σ_δ_zero, Category.assoc, hB])
  rw [horn.ι_ι] at h₁ h₂
  refine ⟨X ◁ stdSimplex.δ 1 ≫ F, ?_, ?_, ?_, ?_⟩
  · rw [← h₁]
    simp only [← Category.assoc, ι₀_whiskerLeft_δ]
    rfl
  · rw [← h₂]
    simp only [← Category.assoc, ι₁_whiskerLeft_δ]
    rfl
  · rw [← whisker_exchange_assoc, h₃, ← whiskerLeft_comp_assoc,
      stdSimplex_δ_one_comp_σ_one, whiskerLeft_id, Category.id_comp]
  · rw [Category.assoc, h₄, ← whiskerLeft_comp_assoc,
      stdSimplex_δ_one_comp_σ_one, whiskerLeft_id, Category.id_comp]

end SSet
