import Canon.AlgebraicTopology.FactorizationHomology.RanSpace
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite

universe u v w

/-- A functor `F : U(X) → C` is a cosheaf on `X`: for every `c ∈ C` the presheaf of sets
`U ↦ Hom_C(F U, c)` is a sheaf on `X`.
See more: Lurie, Higher Algebra, Definition 5.5.4.1.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Remark D.4.1, p. 425-426.
Catalogue: ht-def-cosheaf. -/
def IsCosheaf {X : TopCat.{w}} {C : Type v} [Category.{u} C] (F : Opens X ⥤ C) : Prop :=
  ∀ c : C, TopCat.Presheaf.IsSheaf (F.op ⋙ yoneda.obj c)

namespace RanSpace

variable {M : Type u}

/-- The iterated product `⋆_{i ∈ ι} U_i = {⋃_i S_i : S_i ∈ U_i}` of subsets of `Ran(M)` (empty for
the empty family, as `Ran(M)` has no empty point).
See more: Lurie, Higher Algebra, Definition 5.5.4.9.
Catalogue: ht-def-the-operad-category-fact-m-and-its-underlying-category-fact. -/
def iStarProd {ι : Type*} (U : ι → Set (RanSpace M)) : Set (RanSpace M) :=
  {S | ∃ T : ι → RanSpace M, (∀ i, T i ∈ U i) ∧ S.1 = ⋃ i, (T i).1}

variable [TopologicalSpace M]

/-- A constructible cosheaf on `Ran(M)`: a cosheaf each of whose sheaves of sets
`U ↦ Hom_C(F U, c)` is constructible.
See more: Lurie, Higher Algebra, Definition 5.5.4.1.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Remark D.4.1, p. 425-426.
Catalogue: ht-def-cosheaf. -/
def IsConstructibleCosheaf {C : Type v} [Category.{u} C] (F : Opens (RanSpace M) ⥤ C) : Prop :=
  ∃ h : IsCosheaf (X := TopCat.of (RanSpace M)) F,
    ∀ c : C, IsConstructible M ⟨F.op ⋙ yoneda.obj c, h c⟩

variable (M) in
/-- An object of `Fact(M)^⊗`: a finite sequence `(U_1, …, U_n)` of open subsets of `Ran(M)`.
See more: Lurie, Higher Algebra, Definition 5.5.4.9.
Catalogue: ht-def-the-operad-category-fact-m-and-its-underlying-category-fact. -/
structure FactTensor where
  /-- The length `n` of the sequence. -/
  n : ℕ
  /-- The open sets `U_1, …, U_n`. -/
  U : Fin n → Opens (RanSpace M)

/-- A morphism `(U_1, …, U_m) → (V_1, …, V_n)` of `Fact(M)^⊗`: a surjective `α : ⟨m⟩ → ⟨n⟩` in
`Fin_*` such that for every `i` the `U_j` with `α(j) = i` are pairwise independent,
`⋆_{α(j) = i} U_j ⊆ V_i`, and `Supp U_j ⊆ Supp V_i` (on the support condition, see the module
doc).
See more: Lurie, Higher Algebra, Definition 5.5.4.9.
Catalogue: ht-def-the-operad-category-fact-m-and-its-underlying-category-fact. -/
structure FactTensor.Hom (X Y : FactTensor M) where
  /-- The map `α : ⟨m⟩ → ⟨n⟩` of pointed finite sets. -/
  α : Option (Fin X.n) → Option (Fin Y.n)
  map_none : α none = none
  surjective : Function.Surjective α
  independent : ∀ i j k, j ≠ k → α (some j) = some i → α (some k) = some i →
    Independent (X.U j : Set (RanSpace M)) (X.U k)
  starProd_subset : ∀ i,
    iStarProd (fun j : {j // α (some j) = some i} => (X.U j : Set (RanSpace M))) ⊆ Y.U i
  /-- Support containment `Supp U_j ⊆ Supp V_α(j)`. It follows from `starProd_subset` when the
  `U_k` with `α(k) = α(j)` are nonempty; it excludes fibres whose `⋆` is empty only because one
  of its open sets is, which makes the morphisms closed under composition. -/
  support_subset : ∀ i j, α (some j) = some i →
    support (X.U j : Set (RanSpace M)) ⊆ support (Y.U i)

/-- The category `Fact(M)^⊗`: identities have `α = id`, the composite of `f` and `g` has
`α = g.α ∘ f.α`.
See more: Lurie, Higher Algebra, Definition 5.5.4.9.
Catalogue: ht-def-the-operad-category-fact-m-and-its-underlying-category-fact. -/
instance : Category (FactTensor M) where
  Hom := FactTensor.Hom
  id X :=
    { α := id
      map_none := rfl
      surjective := Function.surjective_id
      independent := fun _ _ _ hjk hj hk => (hjk (Option.some_injective _ (hj.trans hk.symm))).elim
      starProd_subset := fun i => by
        rintro S ⟨T, hT, hS⟩
        have : S = T ⟨i, rfl⟩ := Subtype.ext (hS.trans (Set.Subset.antisymm
          (Set.iUnion_subset fun ⟨j, hj⟩ => by cases Option.some_injective _ hj; exact subset_rfl)
          (Set.subset_iUnion (fun j => (T j).1) _)))
        rw [this]
        exact hT ⟨i, rfl⟩
      support_subset := fun _ _ h => by cases Option.some_injective _ h; exact subset_rfl }
  comp {X Y Z} f g :=
    have key : ∀ i j, g.α (f.α (some j)) = some i →
        ∃ a, f.α (some j) = some a ∧ g.α (some a) = some i := fun i j h => by
      cases ha : f.α (some j) with
      | none => rw [ha, g.map_none] at h; cases h
      | some a => rw [ha] at h; exact ⟨a, rfl, h⟩
    { α := g.α ∘ f.α
      map_none := by simp only [Function.comp_apply, f.map_none, g.map_none]
      surjective := g.surjective.comp f.surjective
      independent := fun i j k hjk hj hk => by
        obtain ⟨a, ha, hai⟩ := key i j hj
        obtain ⟨b, hb, hbi⟩ := key i k hk
        by_cases hab : a = b
        · subst hab
          exact f.independent a j k hjk ha hb
        · exact Disjoint.mono (f.support_subset a j ha) (f.support_subset b k hb)
            (g.independent i a b hab hai hbi)
      starProd_subset := fun i => by
        rintro S ⟨T, hT, hS⟩
        have hT' : ∀ (a : {a // g.α (some a) = some i}) (j : {j // f.α (some j) = some a.1}),
            (g.α ∘ f.α) (some j.1) = some i := fun a j => by
          simp only [Function.comp_apply, j.2, a.2]
        let R : {a // g.α (some a) = some i} → RanSpace M := fun a =>
          ⟨⋃ j, (T ⟨j.1, hT' a j⟩).1, Set.finite_iUnion fun _ => (T _).2.1, by
            obtain ⟨o, ho⟩ := f.surjective (some a.1)
            cases o with
            | none => rw [f.map_none] at ho; cases ho
            | some j => exact Set.nonempty_iUnion.2 ⟨⟨j, ho⟩, (T _).2.2⟩⟩
        refine g.starProd_subset i
          ⟨R, fun a => f.starProd_subset a.1 ⟨_, fun j => hT ⟨j.1, hT' a j⟩, rfl⟩, ?_⟩
        rw [hS]
        ext x
        simp only [Set.mem_iUnion, R]
        constructor
        · rintro ⟨j, hx⟩
          obtain ⟨a, ha, hai⟩ := key i j.1 j.2
          exact ⟨⟨a, hai⟩, ⟨j.1, ha⟩, hx⟩
        · rintro ⟨_, j, hx⟩
          exact ⟨_, hx⟩
      support_subset := fun i j hj =>
        let ⟨a, ha, hai⟩ := key i j hj
        (f.support_subset a j ha).trans (g.support_subset i a hai) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The one-term sequence `(U)`: `Fact(M) = Fact(M)^⊗ ×_{Fin_*} {⟨1⟩}` is `Opens (RanSpace M)`.
See more: Lurie, Higher Algebra, Definition 5.5.4.9.
Catalogue: ht-def-the-operad-category-fact-m-and-its-underlying-category-fact. -/
abbrev FactTensor.single (U : Opens (RanSpace M)) : FactTensor M := ⟨1, fun _ => U⟩

/-- `Ran(U) ⊆ Ran(M)` for `U ⊆ M` open: the open set `Ran({U})` of finite sets inside `U`.
See more: Lurie, Higher Algebra, p. 985, unnumbered (between Definition 5.5.4.9 and Theorem 5.5.4.10).
See more: Lurie, Higher Algebra, p. 985, prose.
Catalogue: ht-con-the-operad-n-fact-m-and-the-canonical-map-of-operads-n-disk. -/
def ranOpen (U : Opens M) : Opens (RanSpace M) :=
  ⟨basicSet fun _ : Fin 1 => (U : Set M), isOpen_generateFrom_of_mem
    ⟨0, fun _ => U, fun _ => U.2, fun i j h => (h (Fin.ext (by omega))).elim, rfl⟩⟩

/-- `Ψ` on objects: `(U_1, …, U_n) ↦ (Ran(U_1), …, Ran(U_n))`.
See more: Lurie, Higher Algebra, p. 985, unnumbered (between Definition 5.5.4.9 and Theorem 5.5.4.10).
See more: Lurie, Higher Algebra, p. 985, prose.
Catalogue: ht-con-the-operad-n-fact-m-and-the-canonical-map-of-operads-n-disk. -/
def psiObj {n : ℕ} (U : Fin n → Opens M) : FactTensor M := ⟨n, fun i => ranOpen (U i)⟩

/-- `Ψ` on morphisms: a morphism `(U_1, …, U_m) → (V_1, …, V_n)` of `U(M)^⊗_nu` (a surjective `α`
with the `U_j`, `α(j) = i`, pairwise disjoint and inside `V_i`) goes to `α` in `Fact(M)^⊗`.
See more: Lurie, Higher Algebra, p. 985, unnumbered (between Definition 5.5.4.9 and Theorem 5.5.4.10).
See more: Lurie, Higher Algebra, p. 985, prose.
Catalogue: ht-con-the-operad-n-fact-m-and-the-canonical-map-of-operads-n-disk. -/
def psiHom {m n : ℕ} (U : Fin m → Opens M) (V : Fin n → Opens M)
    (α : Option (Fin m) → Option (Fin n)) (h₀ : α none = none) (hα : Function.Surjective α)
    (hd : ∀ i j k, j ≠ k → α (some j) = some i → α (some k) = some i →
      Disjoint (U j : Set M) (U k))
    (hle : ∀ i j, α (some j) = some i → (U j : Set M) ⊆ V i) : psiObj U ⟶ psiObj V :=
  have key : ∀ W : Opens M, support (ranOpen W : Set (RanSpace M)) ⊆ W := fun W x hx => by
    obtain ⟨S, hS, hxS⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨_, h⟩ := Set.mem_iUnion.1 (hS.1 hxS)
    exact h
  { α := α
    map_none := h₀
    surjective := hα
    independent := fun i j k hjk hj hk => (hd i j k hjk hj hk).mono (key (U j)) (key (U k))
    starProd_subset := fun i => by
      rintro S ⟨T, hT, hS⟩
      have hsub : S.1 ⊆ V i := fun x hx => by
        rw [hS] at hx
        obtain ⟨⟨j, hj⟩, hx⟩ := Set.mem_iUnion.1 hx
        obtain ⟨_, h⟩ := Set.mem_iUnion.1 ((hT ⟨j, hj⟩).1 hx)
        exact hle i j hj h
      obtain ⟨x, hx⟩ := S.2.2
      exact ⟨fun y hy => Set.mem_iUnion.2 ⟨0, hsub hy⟩, fun _ => ⟨x, hx, hsub hx⟩⟩
    support_subset := fun i j hj => (key (U j)).trans fun x hx =>
      Set.mem_iUnion₂.2 ⟨⟨{x}, Set.finite_singleton x, Set.singleton_nonempty x⟩,
        ⟨fun y hy => Set.mem_iUnion.2 ⟨0, by rw [Set.mem_singleton_iff.1 hy]; exact hle i j hj hx⟩,
          fun _ => ⟨x, rfl, hle i j hj hx⟩⟩, rfl⟩ }

/-- A factorizable cosheaf on `Ran(M)`: a constructible cosheaf `F` with the structure maps
`F U ⊗ F V → F W` (`U, V` independent, `U ⋆ V ⊆ W`) of a `Fact(M)^⊗`-algebra, natural in `U, V, W`,
symmetric and associative, such that `F U ⊗ F V → F (U ⋆ V)` is invertible when `U ⋆ V` is open.
See more: Lurie, Higher Algebra, Remark 5.5.4.11, unnumbered.
See more: Lurie, Higher Algebra, Remark 5.5.4.11.
Catalogue: ht-def-factorizable-cosheaf-beilinson-drinfeld. -/
structure FactorizableCosheaf (M : Type u) [TopologicalSpace M] (C : Type v) [Category.{u} C]
    [MonoidalCategory C] [SymmetricCategory C] where
  /-- The underlying functor `Fact(M) → C`. -/
  toFunctor : Opens (RanSpace M) ⥤ C
  isConstructibleCosheaf : IsConstructibleCosheaf toFunctor
  /-- The structure map `F U ⊗ F V → F W`. -/
  mul (U V W : Opens (RanSpace M)) : Independent (U : Set (RanSpace M)) V →
    starProd (U : Set (RanSpace M)) V ⊆ W → (toFunctor.obj U ⊗ toFunctor.obj V ⟶ toFunctor.obj W)
  mul_natural (U U' V V' W W' : Opens (RanSpace M)) (hU : U' ≤ U) (hV : V' ≤ V) (hW : W ≤ W')
    (h h' s s') : (toFunctor.map (homOfLE hU) ⊗ₘ toFunctor.map (homOfLE hV)) ≫ mul U V W h s ≫
      toFunctor.map (homOfLE hW) = mul U' V' W' h' s'
  mul_comm (U V W : Opens (RanSpace M)) (h h' s s') :
    (β_ _ _).hom ≫ mul V U W h' s' = mul U V W h s
  mul_assoc (U V X W W' Y : Opens (RanSpace M)) (h₁ s₁ h₂ s₂ h₃ s₃ h₄ s₄) :
    (α_ _ _ _).hom ≫ toFunctor.obj U ◁ mul V X W' h₂ s₂ ≫ mul U W' Y h₄ s₄ =
      mul U V W h₁ s₁ ▷ toFunctor.obj X ≫ mul W X Y h₃ s₃
  isIso_mul (U V : Opens (RanSpace M)) (h) (hUV : IsOpen (starProd (U : Set (RanSpace M)) V)) :
    IsIso (mul U V ⟨_, hUV⟩ h subset_rfl)

end RanSpace
