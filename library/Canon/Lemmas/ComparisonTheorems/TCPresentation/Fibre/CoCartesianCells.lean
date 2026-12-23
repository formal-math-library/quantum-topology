/-
Composition with coCartesian 1-cells.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.CoCartesian
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Faces
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.NormalForms
import Canon.Lemmas.InfinityCat.CoCartesianFactor

/-!
# Composition with coCartesian 1-cells

Let the Duskin nerve of a bicategory map to the nerve of a category.  Composition with a 1-cell
whose edge is coCartesian is a bijection on the invertible 2-cells between 1-cells with the same
image.

* `ComparisonTheorems.TCPresentation.app_cellEdge_eq`: composition with a 1-cell over an identity does not
  change the image.
* `ComparisonTheorems.TCPresentation.exists_whiskerLeftIso_eq`: surjectivity.
* `ComparisonTheorems.TCPresentation.whiskerLeftIso_injective`: injectivity.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Opposite Published2.DuskinNerve InfinityCat

namespace ComparisonTheorems.TCPresentation

section Nerve

variable {X : SSet.{u}} {D : Type u} [Category.{0} D]

/-- The first edge of a triangle. -/
theorem firstEdge_eq_δ_two (t : X _⦋2⦌) : firstEdge t = X.δ 2 t := by
  refine congrArg (fun φ => X.map φ t) (Quiver.Hom.unop_inj ?_)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  fin_cases a <;> rfl

/-- Tetrahedra of the nerve with the same first triangle and the same last edge are equal. -/
theorem nerve_ext_three {s t : (nerve D) _⦋3⦌} (h : (nerve D).δ 3 s = (nerve D).δ 3 t)
    (h' : (nerve D).δ 0 ((nerve D).δ 0 s) = (nerve D).δ 0 ((nerve D).δ 0 t)) : s = t := by
  have h₀ : (nerve D).δ 0 s = (nerve D).δ 0 t := nerve_ext_two
    ((δ_comp_δ_apply (i := 0) (j := 2) (by decide) s).symm.trans
      ((congrArg ((nerve D).δ 0) h).trans (δ_comp_δ_apply (i := 0) (j := 2) (by decide) t))) h'
  refine nerve_ext_of_faces fun j => ?_
  fin_cases j
  · exact h₀
  · exact nerve_ext_two
      ((δ_comp_δ_apply (i := 1) (j := 2) (by decide) s).symm.trans
        ((congrArg ((nerve D).δ 1) h).trans (δ_comp_δ_apply (i := 1) (j := 2) (by decide) t)))
      ((δ_comp_δ_apply (i := 0) (j := 0) le_rfl s).trans
        (h'.trans (δ_comp_δ_apply (i := 0) (j := 0) le_rfl t).symm))
  · exact nerve_ext_two
      ((δ_comp_δ_apply (i := 2) (j := 2) le_rfl s).symm.trans
        ((congrArg ((nerve D).δ 2) h).trans (δ_comp_δ_apply (i := 2) (j := 2) le_rfl t)))
      ((δ_comp_δ_apply (i := 0) (j := 1) (by decide) s).trans
        ((congrArg ((nerve D).δ 1) h₀).trans (δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).symm))
  · exact h

end Nerve

variable {B : Type v} [Bicategory.{w, w'} B] {D : Type (max v w w')} [Category.{0} D]
  {p : duskinNerve B ⟶ nerve D} {x y z : B} {e : x ⟶ y}

/-- The edge of an identity is degenerate. -/
theorem cellEdge_one (x : B) : cellEdge (𝟙 x) = (duskinNerve B).σ 0 (cellVertex x) := by
  obtain ⟨s, hs⟩ := cellEdge_id x
  obtain rfl : s = cellVertex x := (δ_comp_σ_self_apply 0 s).symm.trans
    ((congrArg ((duskinNerve B).δ 0) hs).symm.trans (δ_zero_cellEdge (𝟙 x)))
  exact hs

/-- A composite with a 1-cell over an identity lies over the same edge. -/
theorem app_cellEdge_eq {a : x ⟶ y} {b : y ⟶ z} {c : x ⟶ z} (θ : a ≫ b ≅ c) {s : (nerve D) _⦋0⦌}
    (hb : p.app _ (cellEdge b) = (nerve D).σ 0 s) :
    p.app _ (cellEdge c) = p.app _ (cellEdge a) := by
  obtain ⟨k₂, k₀, k₁⟩ := δ_cellTriangle θ
  have h : p.app _ (cellTriangle θ) = (nerve D).σ 1 (p.app _ (cellEdge a)) := by
    refine nerve_ext_two ?_ ?_
    · refine (SSet.δ_naturality_apply p 2 _).symm.trans ?_
      exact (congrArg (p.app _) k₂).trans (δ_comp_σ_succ_apply 1 _).symm
    · refine (SSet.δ_naturality_apply p 0 _).symm.trans ((congrArg (p.app _) k₀).trans
        (hb.trans (Eq.trans (congrArg ((nerve D).σ 0) ?_)
          (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).symm)))
      refine (δ_comp_σ_succ_apply 0 s).symm.trans ((congrArg ((nerve D).δ 1) hb).symm.trans ?_)
      rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, δ_one_cellEdge, δ_zero_cellEdge]
  refine (congrArg (p.app _) k₁).symm.trans ((SSet.δ_naturality_apply p 1 _).trans
    ((congrArg ((nerve D).δ 1) h).trans (δ_comp_σ_self_apply 1 _)))

/-- Composition with a coCartesian 1-cell is surjective on invertible 2-cells. -/
theorem exists_whiskerLeftIso_eq (he : IsCoCartesianEdge p (cellEdge e)) {g g' : y ⟶ z}
    (h : p.app _ (cellEdge g) = p.app _ (cellEdge g')) (κ : e ≫ g ≅ e ≫ g') :
    ∃ θ : g ≅ g', whiskerLeftIso e θ = κ := by
  obtain ⟨p₃₂, p₃₀, p₃₁⟩ := δ_cellTriangle (Iso.refl (e ≫ g))
  obtain ⟨p₂₂, p₂₀, p₂₁⟩ := δ_cellTriangle (Iso.refl (e ≫ g'))
  obtain ⟨p₁₂, p₁₀, p₁₁⟩ := δ_cellTriangle (ρ_ (e ≫ g) ≪≫ κ)
  have hδ := fun (i : Fin 3) {t t' : (duskinNerve B) _⦋2⦌}
      (h : p.app _ ((duskinNerve B).δ i t) = p.app _ ((duskinNerve B).δ i t')) =>
    (SSet.δ_naturality_apply p i t).symm.trans (h.trans (SSet.δ_naturality_apply p i t'))
  obtain ⟨S, hS, -⟩ := he.exists_simplex (m := 1)
    ![cellTriangle (ρ_ (e ≫ g) ≪≫ κ), cellTriangle (ρ_ (e ≫ g) ≪≫ κ),
      cellTriangle (Iso.refl (e ≫ g')), cellTriangle (Iso.refl (e ≫ g))] (by
      intro a b hab ha hb
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact absurd rfl ha | skip
      · exact p₂₁.trans p₁₁.symm
      · exact p₃₁.trans p₁₂.symm
      · exact p₃₂.trans p₂₂.symm)
    (p.app _ ((duskinNerve B).σ 2 (cellTriangle (Iso.refl (e ≫ g))))) (by
      intro j hj
      refine (SSet.δ_naturality_apply p j _).symm.trans ?_
      fin_cases j
      · exact absurd rfl hj
      · refine (congrArg (p.app _) (δ_comp_σ_of_le_apply (n := 1) (i := 1) (j := 1) le_rfl _)).trans
          (nerve_ext_two (hδ 2 (congrArg (p.app _) ?_)) (hδ 0 (congrArg (p.app _) ?_)))
        · exact (δ_comp_σ_succ_apply 1 _).trans (p₃₁.trans p₁₂.symm)
        · refine (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).trans ?_
          refine Eq.trans ?_ ((cellEdge_one z).symm.trans p₁₀.symm)
          exact congrArg ((duskinNerve B).σ 0) ((congrArg ((duskinNerve B).δ 0) p₃₁).trans
            (δ_zero_cellEdge _))
      · refine (congrArg (p.app _) (δ_comp_σ_self_apply 2 _)).trans (nerve_ext_two
          (hδ 2 (congrArg (p.app _) (p₃₂.trans p₂₂.symm))) (hδ 0 ?_))
        exact (congrArg (p.app _) p₃₀).trans (h.trans (congrArg (p.app _) p₂₀.symm))
      · exact congrArg (p.app _) (δ_comp_σ_succ_apply 2 _)) ((firstEdge_eq_δ_two _).trans p₃₂)
  have h₁ : (duskinNerve B).δ 1 S = cellTriangle (ρ_ (e ≫ g) ≪≫ κ) := hS 1 (by decide)
  have h₂ : (duskinNerve B).δ 2 S = cellTriangle (Iso.refl (e ≫ g')) := hS 2 (by decide)
  have h₃ : (duskinNerve B).δ 3 S = cellTriangle (Iso.refl (e ≫ g)) := hS 3 (by decide)
  obtain ⟨θ, hθ⟩ := exists_cellTriangle_eq (f := g) (g := 𝟙 z) (h := g')
    (T := (duskinNerve B).δ 0 S)
    ((δ_comp_δ_apply (i := 0) (j := 2) (by decide) S).symm.trans
      ((congrArg ((duskinNerve B).δ 0) h₃).trans p₃₀))
    ((δ_comp_δ_apply (i := 0) (j := 0) le_rfl S).symm.trans
      ((congrArg ((duskinNerve B).δ 0) h₁).trans p₁₀))
    ((δ_comp_δ_apply (i := 0) (j := 1) (by decide) S).symm.trans
      ((congrArg ((duskinNerve B).δ 0) h₂).trans p₂₀))
  have H := isTetrahedron_of_faces h₃ h₁ hθ.symm h₂
  refine ⟨(ρ_ g).symm ≪≫ θ, Iso.ext ?_⟩
  rw [IsTetrahedron] at H
  simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.trans_hom, Category.comp_id] at H
  rw [whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeft_comp,
    ← cancel_epi (ρ_ (e ≫ g)).hom, H]
  simp

/-- Tetrahedra with the same first triangle and the same last edge lie over the same simplex. -/
theorem app_eq_app_of_faces {s t : (duskinNerve B) _⦋3⦌}
    (h : (duskinNerve B).δ 3 s = (duskinNerve B).δ 3 t)
    (h' : (duskinNerve B).δ 0 ((duskinNerve B).δ 0 s) =
      (duskinNerve B).δ 0 ((duskinNerve B).δ 0 t)) : p.app _ s = p.app _ t := by
  refine nerve_ext_three ((SSet.δ_naturality_apply p 3 s).symm.trans
    ((congrArg (p.app _) h).trans (SSet.δ_naturality_apply p 3 t))) ?_
  rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply,
    ← SSet.δ_naturality_apply, h']

/-- The last edge of the tetrahedron on a triangle that repeats its last vertex. -/
theorem δ_zero_δ_zero_σ_two {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} {t : (duskinNerve B) _⦋2⦌}
    {θ : f ≫ g ≅ h} (ht : t = cellTriangle θ) : (duskinNerve B).δ 0
      ((duskinNerve B).δ 0 ((duskinNerve B).σ 2 t)) = cellEdge (𝟙 z) := by
  subst ht
  refine (congrArg ((duskinNerve B).δ 0) (δ_comp_σ_of_le_apply (n := 1) (i := 0) (j := 1)
    (by decide) _)).trans ((δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).trans ?_)
  rw [(δ_cellTriangle θ).2.1, δ_zero_cellEdge, cellEdge_one]

/-- Composition with a coCartesian 1-cell is injective on invertible 2-cells. -/
theorem whiskerLeftIso_injective (he : IsCoCartesianEdge p (cellEdge e)) {g g' : y ⟶ z} :
    Function.Injective fun θ : g ≅ g' => whiskerLeftIso e θ := by
  intro θ θ' H
  have H : e ◁ θ.hom = e ◁ θ'.hom := congrArg Iso.hom H
  obtain ⟨S₄, a₃, a₁, a₀, a₂⟩ := IsTetrahedron.exists_simplex (t₃ := Iso.refl (e ≫ g))
    (t₁ := ρ_ (e ≫ g) ≪≫ whiskerLeftIso e θ) (t₀ := ρ_ g ≪≫ θ) (t₂ := Iso.refl (e ≫ g'))
    (by simp [IsTetrahedron])
  obtain ⟨S₃, b₃, b₁, b₀, b₂⟩ := IsTetrahedron.exists_simplex (t₃ := Iso.refl (e ≫ g))
    (t₁ := ρ_ (e ≫ g) ≪≫ whiskerLeftIso e θ') (t₀ := ρ_ g ≪≫ θ') (t₂ := Iso.refl (e ≫ g'))
    (by simp [IsTetrahedron])
  obtain ⟨S₂, c₃, c₁, c₀, c₂⟩ := IsTetrahedron.exists_simplex (t₃ := Iso.refl (e ≫ g'))
    (t₁ := ρ_ (e ≫ g')) (t₀ := ρ_ g') (t₂ := Iso.refl (e ≫ g')) (by simp [IsTetrahedron])
  obtain ⟨S₁, d₃, d₁, d₀, d₂⟩ := IsTetrahedron.exists_simplex
    (t₃ := ρ_ (e ≫ g) ≪≫ whiskerLeftIso e θ) (t₁ := ρ_ (e ≫ g')) (t₀ := λ_ (𝟙 z))
    (t₂ := ρ_ (e ≫ g) ≪≫ whiskerLeftIso e θ') (by simp [IsTetrahedron, H])
  have k {a b c : B} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} {θ : f ≫ g ≅ h}
      {S : (duskinNerve B) _⦋3⦌} (hS : (duskinNerve B).δ 0 S = cellTriangle θ) :
      (duskinNerve B).δ 0 ((duskinNerve B).δ 0 S) = cellEdge g :=
    (congrArg ((duskinNerve B).δ 0) hS).trans (δ_cellTriangle θ).2.1
  obtain ⟨S, hS, -⟩ := he.exists_simplex (m := 2) ![S₁, S₁, S₂, S₃, S₄] (by
      intro a b hab ha hb
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact absurd rfl ha | skip
      · exact c₁.trans d₁.symm
      · exact b₁.trans d₂.symm
      · exact a₁.trans d₃.symm
      · exact b₂.trans c₂.symm
      · exact a₂.trans c₃.symm
      · exact a₃.trans b₃.symm)
    (p.app _ ((duskinNerve B).σ 3 S₄)) (by
      intro j hj
      refine (SSet.δ_naturality_apply p j _).symm.trans ?_
      fin_cases j
      · exact absurd rfl hj
      · refine (congrArg (p.app _) (δ_comp_σ_of_le_apply (n := 2) (i := 1) (j := 2) (by decide)
          _)).trans (app_eq_app_of_faces ?_ ((δ_zero_δ_zero_σ_two a₁).trans (k d₀).symm))
        exact (δ_comp_σ_succ_apply 2 _).trans (a₁.trans d₃.symm)
      · refine (congrArg (p.app _) (δ_comp_σ_of_le_apply (n := 2) (i := 2) (j := 2) le_rfl
          _)).trans (app_eq_app_of_faces ?_ ((δ_zero_δ_zero_σ_two a₂).trans (k c₀).symm))
        exact (δ_comp_σ_succ_apply 2 _).trans (a₂.trans c₃.symm)
      · exact (congrArg (p.app _) (δ_comp_σ_self_apply 3 _)).trans
          (app_eq_app_of_faces (a₃.trans b₃.symm) ((k a₀).trans (k b₀).symm))
      · exact congrArg (p.app _) (δ_comp_σ_succ_apply 3 _)) (by
      refine (firstEdge_δ S₄ 3 (by decide)).symm.trans ((firstEdge_eq_δ_two _).trans ?_)
      exact (congrArg ((duskinNerve B).δ 2) a₃).trans (δ_cellTriangle _).1)
  have T := isTetrahedron_of_faces (S := (duskinNerve B).δ 0 S)
    ((δ_comp_δ_apply (i := 0) (j := 3) (by decide) S).symm.trans
      ((congrArg ((duskinNerve B).δ 0) (hS 4 (by decide))).trans a₀))
    ((δ_comp_δ_apply (i := 0) (j := 1) (by decide) S).symm.trans
      ((congrArg ((duskinNerve B).δ 0) (hS 2 (by decide))).trans c₀))
    ((δ_comp_δ_apply (i := 0) (j := 0) le_rfl S).symm.trans
      ((congrArg ((duskinNerve B).δ 0) (hS 1 (by decide))).trans d₀))
    ((δ_comp_δ_apply (i := 0) (j := 2) (by decide) S).symm.trans
      ((congrArg ((duskinNerve B).δ 0) (hS 3 (by decide))).trans b₀))
  simpa [IsTetrahedron, Iso.ext_iff] using T

end ComparisonTheorems.TCPresentation
