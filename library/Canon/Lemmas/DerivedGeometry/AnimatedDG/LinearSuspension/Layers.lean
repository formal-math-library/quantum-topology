import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.MooreEquivalence
import Mathlib.Tactic.Abel

/-!
# Moore equivalences of layers and of unions

A map of exact sequences of simplicial abelian groups whose outer maps are Moore equivalences has a
Moore equivalence in the middle, and a map of unions is a Moore equivalence when the maps of the
members are.

* `DerivedGeometry.IsMooreEquivalence.of_exact`, `DerivedGeometry.IsMooreEquivalence.of_union`.
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

variable {A B C : SimplicialObject AddCommGrpCat.{u}}

theorem IsMooreNull.sub {n : ℕ} {x x' : A _⦋n⦌} (h : IsMooreNull x) (h' : IsMooreNull x') :
    IsMooreNull (x - x') := by
  obtain ⟨y, hy₀, hy⟩ := h
  obtain ⟨y', hy₀', hy'⟩ := h'
  exact ⟨y - y', by rw [map_sub, hy₀, hy₀'], fun j hj => by rw [map_sub, hy j hj, hy' j hj, sub_zero]⟩

/-- A simplex without faces is detected through an injective map. -/
theorem HasNoFaces.of_map {f : A ⟶ B} (hf : ∀ d, Function.Injective (f.app d)) :
    ∀ {n : ℕ} {x : A _⦋n⦌}, HasNoFaces (f.app _ x) → HasNoFaces x
  | 0, _, _ => trivial
  | _ + 1, x, hx => fun l => hf _ ((app_δ_apply f l x).trans ((hx l).trans (map_zero _).symm))

/-- A map of simplicial abelian groups commutes with a square on elements. -/
theorem app_app_eq {D : SimplicialObject AddCommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C}
    {g' : C ⟶ D} (h : f ≫ g = f' ≫ g') {d : SimplexCategoryᵒᵖ} (x : A.obj d) :
    g.app d (f.app d x) = g'.app d (f'.app d x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h d) x

variable {A' A'' B' B'' : SimplicialObject AddCommGrpCat.{u}}

/-- A map of exact sequences with outer Moore equivalences has one in the middle. -/
theorem IsMooreEquivalence.of_exact {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''}
    (ιA : A' ⟶ A) (πA : A ⟶ A'') (ιB : B' ⟶ B) (πB : B ⟶ B'')
    (hιA : ∀ d, Function.Injective (ιA.app d)) (hιB : ∀ d, Function.Injective (ιB.app d))
    (hπA : ∀ d, Function.Surjective (πA.app d)) (hπB : ∀ d, Function.Surjective (πB.app d))
    (hA : ∀ d (a : A.obj d), πA.app d a = 0 ↔ ∃ a', ιA.app d a' = a)
    (hB : ∀ d (b : B.obj d), πB.app d b = 0 ↔ ∃ b', ιB.app d b' = b)
    (hι : f' ≫ ιB = ιA ≫ f) (hπ : f ≫ πB = πA ≫ f'')
    (hf' : IsMooreEquivalence f') (hf'' : IsMooreEquivalence f'') : IsMooreEquivalence f := by
  have hι' : ∀ {d} (a' : A'.obj d), ιB.app d (f'.app d a') = f.app d (ιA.app d a') := app_app_eq hι
  have hπ' : ∀ {d} (a : A.obj d), πB.app d (f.app d a) = f''.app d (πA.app d a) := app_app_eq hπ
  refine ⟨fun n a ha hfa => ?_, fun n b hb => ?_⟩
  · obtain ⟨W, hW₀, hW⟩ := hfa
    obtain ⟨U'', hU₀'', hU''⟩ := hf''.injective _ (ha.map πA)
      (by rw [← hπ']; exact IsMooreNull.map πB ⟨W, hW₀, hW⟩)
    obtain ⟨U, hπU, hU⟩ := exists_preimage_horn πA 0 (hπA _) hU''
    obtain ⟨a', ha'⟩ := (hA _ (a - A.δ 0 U)).1 (by
      rw [map_sub, app_δ_apply, hπU, hU₀'', sub_self])
    let Z₁ : B _⦋n + 1⦌ := W - f.app _ U
    have hZ₁ : HasNoFaces (πB.app _ Z₁) := fun (j : Fin (n + 2)) => by
      rw [← app_δ_apply, map_sub, ← app_δ_apply]
      by_cases hj : j = 0
      · rw [hj, hW₀, ← map_sub, ← ha', hπ', (hA _ _).2 ⟨a', rfl⟩, map_zero]
      · rw [hW j hj, hU j hj, map_zero, sub_zero, map_zero]
    obtain ⟨x'', hx'', T'', hT₀'', hT''⟩ := hf''.surjective _ hZ₁
    obtain ⟨X, hπX, hX⟩ := exists_preimage_horn πA 0 (hπA _) (fun j _ => hx'' j)
    obtain ⟨T, hπT, hT⟩ := exists_preimage_horn πB 0 (hπB _) hT''
    obtain ⟨x₀, hx₀⟩ := (hA _ (A.δ 0 X)).1 (by rw [app_δ_apply, hπX]; exact hx'' 0)
    obtain ⟨z, hz⟩ := (hB _ (Z₁ - f.app _ X - B.δ 0 T)).1 (by
      rw [map_sub, map_sub, app_δ_apply, hπT, hT₀'', hπ', hπX, sub_self])
    have hzface : ∀ j : Fin (n + 2), B.δ j (Z₁ - f.app _ X - B.δ 0 T) =
        if j = 0 then ιB.app _ (f'.app _ (a' - x₀)) else 0 := fun j => by
      have hT' := hasNoFaces_δ_zero hT j
      rw [map_sub, map_sub, map_sub, hT', sub_zero, ← app_δ_apply f, ← app_δ_apply f]
      split_ifs with hj
      · rw [hj, hW₀, map_sub (f'.app _).hom, map_sub (ιB.app _).hom, hι', hι', ha', hx₀, map_sub]
      · rw [hW j hj, hU j hj, hX j hj, map_zero, sub_zero, sub_zero]
    obtain ⟨v, hv₀, hv⟩ := hf'.injective (a' - x₀)
      ((HasNoFaces.of_map hιA (ha'.symm ▸ ha.sub (hasNoFaces_δ_zero hU))).sub
        (HasNoFaces.of_map hιA (hx₀.symm ▸ hasNoFaces_δ_zero hX)))
      ⟨z, hιB _ (by rw [app_δ_apply, hz, hzface, if_pos rfl]),
        fun j hj => hιB _ (by rw [app_δ_apply, hz, hzface, if_neg hj, map_zero])⟩
    have h₁ : IsMooreNull (a - A.δ 0 U) := by
      rw [← ha', ← sub_add_cancel a' x₀, map_add, hx₀]
      exact (IsMooreNull.map ιA ⟨v, hv₀, hv⟩).add ⟨X, rfl, hX⟩
    have h := h₁.add (⟨U, rfl, hU⟩ : IsMooreNull (A.δ 0 U))
    rwa [sub_add_cancel] at h
  · obtain ⟨a'', ha'', W'', hW₀'', hW''⟩ := hf''.surjective _ (hb.map πB)
    obtain ⟨W, hπW, hW⟩ := exists_preimage_horn πB 0 (hπB _) hW''
    let b₁ := b - B.δ 0 W
    have hb₁ : HasNoFaces b₁ := hb.sub (hasNoFaces_δ_zero hW)
    have hπb₁ : πB.app _ b₁ = f''.app _ a'' := by
      rw [map_sub, app_δ_apply, hπW, hW₀'', sub_sub_cancel]
    -- a lift of the class without faces
    obtain ⟨a, ha, hπa⟩ : ∃ a, HasNoFaces a ∧ πA.app _ a = a'' := by
      cases n with
      | zero =>
        obtain ⟨a, rfl⟩ := hπA _ a''
        exact ⟨a, trivial, rfl⟩
      | succ m =>
        obtain ⟨X, hπX, hX⟩ := exists_preimage_horn πA 0 (hπA _) (fun j _ => ha'' j)
        obtain ⟨x₀, hx₀⟩ := (hA _ (A.δ 0 X)).1 (by rw [app_δ_apply, hπX]; exact ha'' 0)
        obtain ⟨z, hz⟩ := (hB _ (f.app _ X - b₁)).1 (by
          rw [map_sub, hπ', hπX, hπb₁, sub_self])
        have hzface : ∀ j : Fin (m + 2), B.δ j (f.app _ X - b₁) =
            if j = 0 then ιB.app _ (f'.app _ x₀) else 0 := fun j => by
          rw [map_sub, hb₁ j, sub_zero, ← app_δ_apply]
          split_ifs with hj
          · rw [hj, hι', hx₀]
          · rw [hX j hj, map_zero]
        obtain ⟨v, hv₀, hv⟩ := hf'.injective x₀
          (HasNoFaces.of_map hιA (hx₀.symm ▸ hasNoFaces_δ_zero hX))
          ⟨z, hιB _ (by rw [app_δ_apply, hz, hzface, if_pos rfl]),
            fun j hj => hιB _ (by rw [app_δ_apply, hz, hzface, if_neg hj, map_zero])⟩
        refine ⟨X - ιA.app _ v, fun (j : Fin (m + 2)) => ?_, by
          rw [map_sub, (hA _ _).2 ⟨v, rfl⟩, hπX, sub_zero]⟩
        rw [map_sub, ← app_δ_apply]
        by_cases hj : j = 0
        · rw [hj, hv₀, hx₀, sub_self]
        · rw [hv j hj, hX j hj, map_zero, sub_zero]
    obtain ⟨b', hb'⟩ := (hB _ (b₁ - f.app _ a)).1 (by rw [map_sub, hπb₁, hπ', hπa, sub_self])
    obtain ⟨a', ha', hn⟩ := hf'.surjective b'
      (HasNoFaces.of_map hιB (hb'.symm ▸ hb₁.sub (ha.map f)))
    refine ⟨a + ιA.app _ a', ?_, ?_⟩
    · cases n with
      | zero => trivial
      | succ m => exact fun l => by rw [map_add, ha l, (ha'.map ιA) l, add_zero]
    · have h : b - f.app _ (a + ιA.app _ a') = B.δ 0 W + ιB.app _ (b' - f'.app _ a') := by
        rw [map_add, map_sub (ιB.app _).hom, hb', hι']
        simp only [b₁]
        abel
      rw [h]
      exact IsMooreNull.add ⟨W, rfl, hW⟩ (hn.map ιB)

/-- A map of unions is a Moore equivalence when the maps of the members are. -/
theorem IsMooreEquivalence.of_union {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)]
    {a b : I → SimplicialObject AddCommGrpCat.{u}} {f : A ⟶ B} (g : ∀ i, a i ⟶ b i)
    (ιA : ∀ i, a i ⟶ A) (ιB : ∀ i, b i ⟶ B)
    (hιA : ∀ i d, Function.Injective ((ιA i).app d))
    (hιB : ∀ i d, Function.Injective ((ιB i).app d))
    (hsqr : ∀ i, g i ≫ ιB i = ιA i ≫ f)
    (hA : ∀ d (x : A.obj d), ∃ i, ∀ i', i ≤ i' → ∃ x', (ιA i').app d x' = x)
    (hB : ∀ d (x : B.obj d), ∃ i, ∀ i', i ≤ i' → ∃ x', (ιB i').app d x' = x)
    (hg : ∀ i, IsMooreEquivalence (g i)) : IsMooreEquivalence f where
  injective n x hx := fun ⟨W, hW₀, hW⟩ => by
    obtain ⟨i, hi⟩ := hA _ x
    obtain ⟨j, hj⟩ := hB _ W
    obtain ⟨l, hil, hjl⟩ := exists_ge_ge i j
    obtain ⟨x', rfl⟩ := hi l hil
    obtain ⟨W', rfl⟩ := hj l hjl
    refine ((hg l).injective x' (HasNoFaces.of_map (hιA l) hx) ⟨W', hιB l _ ?_, fun r hr => ?_⟩).map _
    · rw [app_δ_apply, hW₀, app_app_eq (hsqr l)]
    · exact hιB l _ ((app_δ_apply _ r W').trans ((hW r hr).trans (map_zero _).symm))
  surjective n y hy := by
    obtain ⟨i, hi⟩ := hB _ y
    obtain ⟨y', rfl⟩ := hi i le_rfl
    obtain ⟨x', hx', h⟩ := (hg i).surjective y' (HasNoFaces.of_map (hιB i) hy)
    refine ⟨(ιA i).app _ x', hx'.map _, ?_⟩
    rw [← app_app_eq (hsqr i), ← map_sub]
    exact h.map _

/-- A map with a section over the target is a Moore equivalence when the composite is. -/
theorem IsMooreEquivalence.of_section {f : A ⟶ C} {g : B ⟶ C} {μ : A ⟶ B} {ν : B ⟶ A}
    (hνμ : ν ≫ μ = 𝟙 B) (hfμ : μ ≫ g = f) (hfν : ν ≫ f = g) (hf : IsMooreEquivalence f) :
    IsMooreEquivalence g where
  injective n b hb h := by
    have := (hf.injective (ν.app _ b) (hb.map ν) (by rwa [← hfν] at h)).map μ
    rwa [show μ.app _ (ν.app _ b) = b from
      ConcreteCategory.congr_hom (NatTrans.congr_app hνμ _) b] at this
  surjective n c hc := by
    obtain ⟨a, ha, h⟩ := hf.surjective c hc
    exact ⟨μ.app _ a, ha.map μ, by rwa [← hfμ] at h⟩

end DerivedGeometry
