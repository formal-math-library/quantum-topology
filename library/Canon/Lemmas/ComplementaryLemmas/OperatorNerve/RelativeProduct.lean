import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Faces
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Relative products in the nerve of a category

For a functor `P : D ⥤ B` the morphisms `e i : x ⟶ y i` exhibit `x` as a product of the `y i`
relative to `P` if a morphism to `x` is the same as its image in `B` and a family of morphisms to
the `y i` over the composites (`IsProductOver`). Then the edges of the `e i` exhibit the vertex `x`
as a relative product in the nerve.
-/

universe v' w v u

open CategoryTheory Simplicial SSet Opposite InfinityCat ComparisonTheorems.TCPresentation

namespace ComplementaryLemmas.OperatorNerve

section Nerve

variable {D : Type u} [Category.{v} D] {m : ℕ}

/-- The target of the edge of a morphism. -/
theorem δ_zero_mk₁ {x y : D} (f : x ⟶ y) :
    (nerve D).δ 0 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ y :=
  ComposableArrows.ext₀ rfl

/-- The source of the edge of a morphism. -/
theorem δ_one_mk₁ {x y : D} (f : x ⟶ y) :
    (nerve D).δ 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ x :=
  ComposableArrows.ext₀ rfl

/-- An edge of the nerve between the vertices of two objects is given by a morphism. -/
theorem exists_eq_mk₁ {E : (nerve D) _⦋1⦌} {x y : D}
    (h₁ : (nerve D).δ 1 E = ComposableArrows.mk₀ x)
    (h₀ : (nerve D).δ 0 E = ComposableArrows.mk₀ y) :
    ∃ f : x ⟶ y, E = ComposableArrows.mk₁ f := by
  obtain ⟨x', y', f, rfl⟩ := ComposableArrows.mk₁_surjective E
  obtain rfl : x' = x := congrArg (fun s : ComposableArrows D 0 => s.obj 0) h₁
  obtain rfl : y' = y := congrArg (fun s : ComposableArrows D 0 => s.obj 0) h₀
  exact ⟨f, rfl⟩

/-- The morphisms on the edges of a triangle of the nerve compose. -/
theorem comp_eq {t : (nerve D) _⦋2⦌} {x y z : D} {a : x ⟶ y} {b : y ⟶ z} {c : x ⟶ z}
    (h₂ : (nerve D).δ 2 t = ComposableArrows.mk₁ a) (h₀ : (nerve D).δ 0 t = ComposableArrows.mk₁ b)
    (h₁ : (nerve D).δ 1 t = ComposableArrows.mk₁ c) : a ≫ b = c :=
  (nerve.nonempty_compStruct_iff _ _ _).1 ⟨.mk t h₂ h₀ h₁⟩

/-- Simplices of the nerve of dimension at least two with the same faces are equal. -/
theorem nerve_ext {s t : (nerve D) _⦋m + 2⦌} (h : ∀ j, (nerve D).δ j s = (nerve D).δ j t) :
    s = t := by
  have H : ∂Δ[m + 2].ι ≫ SSet.yonedaEquiv.symm s = ∂Δ[m + 2].ι ≫ SSet.yonedaEquiv.symm t :=
    (boundary_ι_comp_eq_iff _ _).2 fun j => by
      rw [Equiv.apply_symm_apply, h, boundary.ι_ι_assoc, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have key : ∀ {d : ℕ} (_ : d < m + 2) (x : (Δ[m + 2] : SSet.{max u v}) _⦋d⦌),
      (SSet.yonedaEquiv.symm s).app _ x = (SSet.yonedaEquiv.symm t).app _ x := fun {d} hd x => by
    have hx : x ∈ (∂Δ[m + 2] : (Δ[m + 2] : SSet.{max u v}).Subcomplex).obj (op ⦋d⦌) := by
      rw [boundary_obj_eq_univ d (m + 2) hd]
      trivial
    exact congrArg (fun φ : (∂Δ[m + 2] : SSet.{max u v}) ⟶ nerve D => φ.app (op ⦋d⦌) ⟨x, hx⟩) H
  exact SSet.yonedaEquiv.symm.injective (nerve.hom_ext_of_edges (key (by omega)) (key (by omega)))

/-- A triangle of the nerve is given by the morphisms on two of its edges. -/
theorem eq_mk₂ {t : (nerve D) _⦋2⦌} {x y z : D} {a : x ⟶ y} {b : y ⟶ z}
    (h₂ : (nerve D).δ 2 t = ComposableArrows.mk₁ a)
    (h₀ : (nerve D).δ 0 t = ComposableArrows.mk₁ b) : t = ComposableArrows.mk₂ a b := by
  obtain ⟨x', y', z', a', b', rfl⟩ := ComposableArrows.mk₂_surjective t
  rw [nerve.δ₂_mk₂_eq] at h₂
  rw [nerve.δ₀_mk₂_eq] at h₀
  obtain ⟨rfl, rfl, ha⟩ := (mk₁_eq_mk₁_iff _ _).1 h₂
  obtain ⟨_, rfl, hb⟩ := (mk₁_eq_mk₁_iff _ _).1 h₀
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at ha hb
  rw [ha, hb]

/-- In the nerve, a map from a last horn of dimension at least three and a simplex on the missing
face extend to the full simplex. -/
theorem exists_simplex_of_horn {ω : (∂Δ[m + 2] : SSet.{max u v}) ⟶ nerve D}
    {σ : (Λ[m + 3, Fin.last (m + 3)] : SSet.{max u v}) ⟶ nerve D}
    (h : ∀ d (s : (∂Δ[m + 2] : SSet.{max u v}).obj d)
      (t : (Λ[m + 3, Fin.last (m + 3)] : SSet.{max u v}).obj d),
      t.1 = (stdSimplex.δ (Fin.last (m + 3))).app d s.1 → σ.app d t = ω.app d s)
    {s : (nerve D) _⦋m + 2⦌} (hs : ∀ j, (nerve D).δ j s = boundaryFace ω j) :
    ∃ S : (nerve D) _⦋m + 3⦌, (∀ j hj, (nerve D).δ j S = hornFace σ j hj) ∧
      (nerve D).δ (Fin.last (m + 3)) S = s := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_boundary_of_horn h s hs
  obtain ⟨S, hS, -⟩ := existsUnique_boundary_extension_of_isCoskeletal (by omega) φ
  have hS := (boundary_ι_comp_eq_iff _ _).1 hS
  exact ⟨SSet.yonedaEquiv S, fun j hj => (hS j).trans (hφ j hj), (hS _).trans hφ'⟩

end Nerve

/-- The morphisms `e i : x ⟶ y i` exhibit `x` as a product of the `y i` relative to the functor `P`:
a morphism to `x` is the same as its image under `P` and a family of morphisms to the `y i` over the
composites of this image with the images of the `e i`. -/
def IsProductOver {D : Type u} [Category.{v} D] {B : Type w} [Category.{v'} B] (P : D ⥤ B) {n : ℕ}
    {x : D} {y : Fin n → D} (e : ∀ i, x ⟶ y i) : Prop :=
  ∀ ⦃z : D⦄ (α : P.obj z ⟶ P.obj x) (g : ∀ i, z ⟶ y i), (∀ i, α ≫ P.map (e i) = P.map (g i)) →
    ∃! f : z ⟶ x, P.map f = α ∧ ∀ i, f ≫ e i = g i

variable {D B : Type u} [Category.{v} D] [Category.{v} B] (P : D ⥤ B) {n : ℕ} {x : D}
  {y : Fin n → D}

variable {P} {e : ∀ i, x ⟶ y i}

/-- The morphisms of a relative product exhibit a relative product in the nerve. -/
theorem IsProductOver.isDiscreteRelativeLimit (he : IsProductOver P e) :
    IsDiscreteRelativeLimit (nerveMap P) (ComposableArrows.mk₀ x) fun i =>
      ComposableArrows.mk₁ (e i) := by
  intro k ω₀ σ τ₀ τ hx he' hσ hτ₀ hτ hττ₀
  have hA : ∀ j, (nerve B).δ j (SSet.yonedaEquiv τ₀) = (nerveMap P).app _ (boundaryFace ω₀ j) :=
    fun j => by
      rw [(boundary_ι_comp_eq_iff _ _).1 hτ₀ j, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
  have hB : ∀ i j (hj : j ≠ Fin.last (k + 2)),
      (nerve B).δ j (SSet.yonedaEquiv (τ i)) = (nerveMap P).app _ (hornFace (σ i) j hj) :=
    fun i j hj => by
      rw [δ_eq_hornFace (hτ i) j hj, hornFace, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
  have hC : ∀ i, (nerve B).δ (Fin.last (k + 2)) (SSet.yonedaEquiv (τ i)) = SSet.yonedaEquiv τ₀ :=
    fun i => by rw [← yonedaEquiv_δ_comp, hττ₀]
  have hD := fun i => δ_last_hornFace (hσ i)
  suffices H : ∃ s : (nerve D) _⦋k + 1⦌, (∀ j, (nerve D).δ j s = boundaryFace ω₀ j) ∧
      (nerveMap P).app _ s = SSet.yonedaEquiv τ₀ ∧ ∀ i, ∃ S : (nerve D) _⦋k + 2⦌,
        (∀ j hj, (nerve D).δ j S = hornFace (σ i) j hj) ∧
          (nerve D).δ (Fin.last (k + 2)) S = s by
    obtain ⟨s, hs, hps, hS⟩ := H
    refine ⟨SSet.yonedaEquiv.symm s, boundary_ι_comp_eq hs, SSet.yonedaEquiv.injective ?_,
      fun i => ?_⟩
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hps]
    · obtain ⟨S, hS, hS'⟩ := hS i
      refine ⟨SSet.yonedaEquiv.symm S, horn_ι_comp_eq hS, SSet.yonedaEquiv.injective ?_,
        SSet.yonedaEquiv.injective ?_⟩
      · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        refine nerve_ext fun j => (SSet.δ_naturality_apply (nerveMap P) j S).symm.trans ?_
        by_cases hj : j = Fin.last (k + 2)
        · subst hj
          rw [hS', hC, hps]
        · rw [hS j hj, hB i j hj]
      · rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hS']
  match k with
  | 0 =>
    have hx₀ : boundaryFace ω₀ 0 = ComposableArrows.mk₀ x := (SSet.yonedaEquiv_comp _ _).trans
      (hx _ (SSet.stdSimplex.ext _ _ fun q => by fin_cases q; rfl))
    obtain ⟨z, hz⟩ := ComposableArrows.mk₀_surjective (boundaryFace ω₀ 1)
    have he₀ : ∀ i, hornFace (σ i) 0 (by decide) = ComposableArrows.mk₁ (e i) := fun i =>
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg ((σ i).app _)
        (Subtype.ext (SSet.stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)))).trans (he' i)
    choose g hg using fun i => exists_eq_mk₁ (E := hornFace (σ i) 1 (by decide))
      ((hD i 1).trans hz)
      ((δ_hornFace (σ i) (a := 0) (b := 0) le_rfl (by decide) (by decide)).trans
        ((congrArg ((nerve D).δ 0) (he₀ i)).trans (δ_zero_mk₁ _)))
    obtain ⟨α, hα⟩ := exists_eq_mk₁ (E := SSet.yonedaEquiv τ₀)
      ((hA 1).trans ((congrArg ((nerveMap P).app _) hz).trans (nerveMap_app_mk₀ P z)))
      ((hA 0).trans ((congrArg ((nerveMap P).app _) hx₀).trans (nerveMap_app_mk₀ P x)))
    obtain ⟨f, ⟨hf, hfe⟩, -⟩ := he α g fun i => comp_eq (t := SSet.yonedaEquiv (τ i))
      ((hC i).trans hα)
      ((hB i 0 (by decide)).trans ((congrArg ((nerveMap P).app _) (he₀ i)).trans
        (nerveMap_app_mk₁ P _)))
      ((hB i 1 (by decide)).trans ((congrArg ((nerveMap P).app _) (hg i)).trans
        (nerveMap_app_mk₁ P _)))
    refine ⟨ComposableArrows.mk₁ f, fun j => ?_,
      (nerveMap_app_mk₁ P f).trans ((congrArg _ hf).trans hα.symm),
      fun i => ⟨ComposableArrows.mk₂ f (e i), fun j hj => ?_, nerve.δ₂_mk₂_eq _ _⟩⟩
    · fin_cases j
      · exact (δ_zero_mk₁ f).trans hx₀.symm
      · exact (δ_one_mk₁ f).trans hz.symm
    · fin_cases j
      · exact (nerve.δ₀_mk₂_eq _ _).trans (he₀ i).symm
      · exact (nerve.δ₁_mk₂_eq _ _).trans ((congrArg _ (hfe i)).trans (hg i).symm)
      · exact absurd rfl hj
  | 1 =>
    have hx₀ : (nerve D).δ 0 (boundaryFace ω₀ 0) = ComposableArrows.mk₀ x := by
      rw [boundaryFace, SSet.yonedaEquiv_comp, ← SSet.δ_naturality_apply]
      exact hx _ (SSet.stdSimplex.ext _ _ fun q => by fin_cases q; rfl)
    have he₀ : ∀ i, (nerve D).δ 0 (hornFace (σ i) 0 (by decide)) = ComposableArrows.mk₁ (e i) :=
      fun i => by
        rw [hornFace, SSet.yonedaEquiv_comp, ← SSet.δ_naturality_apply]
        exact (congrArg ((σ i).app _)
          (Subtype.ext (SSet.stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl))).trans (he' i)
    obtain ⟨z₀, z₁, a, ha⟩ := ComposableArrows.mk₁_surjective (boundaryFace ω₀ 2)
    obtain ⟨g₁, hg₁⟩ := exists_eq_mk₁ (E := boundaryFace ω₀ 0)
      ((δ_boundaryFace ω₀ (a := 0) (b := 1) (by decide)).symm.trans
        ((congrArg ((nerve D).δ 0) ha).trans (δ_zero_mk₁ a))) hx₀
    obtain ⟨g₀, hg₀⟩ := exists_eq_mk₁ (E := boundaryFace ω₀ 1)
      ((δ_boundaryFace ω₀ (a := 1) (b := 1) le_rfl).symm.trans
        ((congrArg ((nerve D).δ 1) ha).trans (δ_one_mk₁ a)))
      ((δ_boundaryFace ω₀ (a := 0) (b := 0) le_rfl).trans hx₀)
    have hP : P.map a ≫ P.map g₁ = P.map g₀ := comp_eq (t := SSet.yonedaEquiv τ₀)
      ((hA 2).trans ((congrArg ((nerveMap P).app _) ha).trans (nerveMap_app_mk₁ P _)))
      ((hA 0).trans ((congrArg ((nerveMap P).app _) hg₁).trans (nerveMap_app_mk₁ P _)))
      ((hA 1).trans ((congrArg ((nerveMap P).app _) hg₀).trans (nerveMap_app_mk₁ P _)))
    have hT₀ : ∀ i, hornFace (σ i) 0 (by decide) = ComposableArrows.mk₂ g₁ (e i) := fun i =>
      eq_mk₂ ((hD i 0).trans hg₁) (he₀ i)
    have hT₁ : ∀ i, hornFace (σ i) 1 (by decide) = ComposableArrows.mk₂ g₀ (e i) := fun i =>
      eq_mk₂ ((hD i 1).trans hg₀)
        ((δ_hornFace (σ i) (a := 0) (b := 0) le_rfl (by decide) (by decide)).trans (he₀ i))
    have hc : ∀ i, a ≫ g₁ ≫ e i = g₀ ≫ e i := fun i =>
      comp_eq (t := hornFace (σ i) 2 (by decide)) ((hD i 2).trans ha)
        ((δ_hornFace (σ i) (a := 0) (b := 1) (by decide) (by decide) (by decide)).trans
          ((congrArg ((nerve D).δ 1) (hT₀ i)).trans (nerve.δ₁_mk₂_eq _ _)))
        ((δ_hornFace (σ i) (a := 1) (b := 1) le_rfl (by decide) (by decide)).trans
          ((congrArg ((nerve D).δ 1) (hT₁ i)).trans (nerve.δ₁_mk₂_eq _ _)))
    have h : a ≫ g₁ = g₀ := (he (P.map g₀) (fun i => g₀ ≫ e i)
      fun i => (P.map_comp _ _).symm).unique ⟨(P.map_comp _ _).trans hP,
        fun i => (Category.assoc _ _ _).trans (hc i)⟩ ⟨rfl, fun _ => rfl⟩
    have hs : ∀ j, (nerve D).δ j (ComposableArrows.mk₂ a g₁) = boundaryFace ω₀ j := fun j => by
      fin_cases j
      · exact (nerve.δ₀_mk₂_eq _ _).trans hg₁.symm
      · exact (nerve.δ₁_mk₂_eq _ _).trans ((congrArg _ h).trans hg₀.symm)
      · exact (nerve.δ₂_mk₂_eq _ _).trans ha.symm
    exact ⟨ComposableArrows.mk₂ a g₁, hs, nerve_ext fun j =>
      (SSet.δ_naturality_apply (nerveMap P) j _).symm.trans
        ((congrArg ((nerveMap P).app _) (hs j)).trans (hA j).symm),
      fun i => exists_simplex_of_horn (hσ i) hs⟩
  | k + 2 =>
    obtain ⟨ω, hω, -⟩ := existsUnique_boundary_extension_of_isCoskeletal (by omega) ω₀
    have hs := (boundary_ι_comp_eq_iff _ _).1 hω
    exact ⟨SSet.yonedaEquiv ω, hs, nerve_ext fun j =>
      (SSet.δ_naturality_apply (nerveMap P) j _).symm.trans
        ((congrArg ((nerveMap P).app _) (hs j)).trans (hA j).symm),
      fun i => exists_simplex_of_horn (hσ i) hs⟩

end ComplementaryLemmas.OperatorNerve
