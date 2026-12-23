import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointsFamily
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Families of points on skeleta

A family of points on the skeleton of simplices of dimension less than `N` of the shape extends
uniquely to the next skeleton once points at the nondegenerate `N`-simplices are given whose
faces are those of the family.

* `DerivedGeometry.PointsFamilyOn`: families on a subcomplex of the shape.
* `DerivedGeometry.PointsFamilyOn.exists_extension`, `DerivedGeometry.PointsFamilyOn.ext_skeleton`:
  existence and uniqueness of extensions.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k))

/-- Families of points on a subcomplex of the shape. -/
abbrev PointsFamilyOn (A : K.Subcomplex) (B : SimplicialObject (CommAlgCat.{u} k)) :=
  PointsFamily (A.ι ≫ p) B

namespace PointsFamilyOn

variable {p} {B : SimplicialObject (CommAlgCat.{u} k)}

/-- The value of a family at a simplex of the subcomplex. -/
abbrev value {A : K.Subcomplex} (c : PointsFamilyOn p A B) {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
    (h : σ ∈ A.obj n) : (diagramSource p σ).Ring →ₐ[k] B.obj n :=
  c.point ⟨σ, h⟩

theorem map_value {A : K.Subcomplex} (c : PointsFamilyOn p A B) {n l : SimplexCategoryᵒᵖ}
    (θ : n ⟶ l) (σ : K.obj n) (h : σ ∈ A.obj n) :
    (B.map θ).hom.comp (c.value σ h) =
      (c.value (K.map θ σ) (A.map θ h)).comp (diagramTransition p θ σ) :=
  c.map_point θ ⟨σ, h⟩

theorem value_congr {A : K.Subcomplex} (c : PointsFamilyOn p A B) {n : SimplexCategoryᵒᵖ}
    {σ τ : K.obj n} (e : σ = τ) (h : σ ∈ A.obj n) (h' : τ ∈ A.obj n) :
    c.value σ h = (c.value τ h').comp (eqToHom (congrArg (diagramSource p) e) :
      diagramSource p σ ⟶ diagramSource p τ) := by
  subst e
  rfl

/-- The restriction of a family to a smaller subcomplex. -/
def mono {A A' : K.Subcomplex} (hA : A ≤ A') (c : PointsFamilyOn p A' B) :
    PointsFamilyOn p A B where
  point σ := c.value σ.1 (hA _ σ.2)
  map_point θ σ := c.map_value θ σ.1 _

/-- An operator that takes a nondegenerate simplex to a lower skeleton is not surjective. -/
theorem not_surjective_of_map_mem {N l : ℕ} (τ : K.nonDegenerate N) (φ : ⦋l⦌ ⟶ ⦋N⦌)
    (h : K.map φ.op τ.1 ∈ (K.skeleton N).obj _) : ¬Function.Surjective φ.toOrderHom := by
  intro hs
  have : Epi φ := SimplexCategory.epi_iff_surjective.2 hs
  obtain ⟨⟨s, hs⟩⟩ := isSplitEpi_of_epi φ
  have hτ : τ.1 ∈ (K.skeleton N).obj _ := by
    have e : K.map s.op (K.map φ.op τ.1) = τ.1 := by
      rw [← Functor.map_comp_apply, ← op_comp, hs, op_id, Functor.map_id_apply]
    exact e ▸ (K.skeleton N).map s.op h
  exact lt_irrefl N ((K.mem_skeleton_obj_iff_of_nonDegenerate τ N).1 hτ)

/-- Compatibility with the faces gives compatibility with all operators into the lower
skeleton. -/
theorem map_comp_of_faces {N : ℕ} (c : PointsFamilyOn p (K.skeleton N) B) (τ : K.nonDegenerate N)
    (g : (diagramSource p τ.1).Ring →ₐ[k] B.obj (op ⦋N⦌))
    (hg : ∀ (M : ℕ) (hM : M + 1 = N) (j : Fin (M + 2)),
      let δ : op ⦋N⦌ ⟶ op ⦋M⦌ := (SimplexCategory.δ j ≫ eqToHom (by rw [hM])).op
      (B.map δ).hom.comp g =
        (c.value (K.map δ τ.1) (SSet.mem_skeleton _ _ (by omega))).comp (diagramTransition p δ τ.1))
    {l : SimplexCategoryᵒᵖ} (θ : op ⦋N⦌ ⟶ l) (h : K.map θ τ.1 ∈ (K.skeleton N).obj l) :
    (B.map θ).hom.comp g = (c.value (K.map θ τ.1) h).comp (diagramTransition p θ τ.1) := by
  induction l using Opposite.rec with
  | op l =>
  induction l using SimplexCategory.rec with
  | _ l =>
  obtain ⟨φ, rfl⟩ : ∃ φ : ⦋l⦌ ⟶ ⦋N⦌, θ = φ.op := ⟨θ.unop, rfl⟩
  have hs := not_surjective_of_map_mem τ φ h
  cases N with
  | zero => exact absurd (fun y => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) hs
  | succ M =>
    obtain ⟨j, φ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective φ hs
    have hj := hg M rfl j
    simp only [eqToHom_refl, Category.comp_id] at hj
    have e : K.map φ'.op (K.map (SimplexCategory.δ j).op τ.1) =
        K.map (φ' ≫ SimplexCategory.δ j).op τ.1 := (Functor.map_comp_apply K _ _ _).symm
    calc (B.map (φ' ≫ SimplexCategory.δ j).op).hom.comp g
        = (B.map φ'.op).hom.comp ((B.map (SimplexCategory.δ j).op).hom.comp g) := by
          rw [op_comp, B.map_comp, CommAlgCat.hom_comp, AlgHom.comp_assoc]
      _ = ((B.map φ'.op).hom.comp (c.value _ (SSet.mem_skeleton _ _ (by omega)))).comp
            (diagramTransition p (SimplexCategory.δ j).op τ.1) := by
          rw [hj]; rfl
      _ = ((c.value _ ((K.skeleton _).map φ'.op (SSet.mem_skeleton _ _ (by omega)))).comp
            (diagramTransition p φ'.op (K.map (SimplexCategory.δ j).op τ.1))).comp
            (diagramTransition p (SimplexCategory.δ j).op τ.1) := by
          rw [c.map_value]
      _ = _ := by
          rw [c.value_congr e _ h]
          exact congrArg (c.value _ h).comp
            (diagramTransition_comp p (SimplexCategory.δ j).op φ'.op τ.1).symm

section extension

variable {N : ℕ} (c : PointsFamilyOn p (K.skeleton N) B)
  (g : ∀ τ : K.nonDegenerate N, (diagramSource p τ.1).Ring →ₐ[k] B.obj (op ⦋N⦌))

/-- A simplex of the next skeleton outside the lower one is a degeneracy of a nondegenerate one. -/
theorem exists_epi_of_mem_skeleton_succ {n : SimplexCategoryᵒᵖ} {σ : K.obj n}
    (h : σ ∈ (K.skeleton (N + 1)).obj n) (h' : σ ∉ (K.skeleton N).obj n) :
    ∃ (θ : op ⦋N⦌ ⟶ n) (τ : K.nonDegenerate N),
      Function.Surjective θ.unop.toOrderHom ∧ σ = K.map θ τ.1 := by
  induction n using Opposite.rec with
  | op n =>
  induction n using SimplexCategory.rec with
  | _ n =>
  obtain ⟨m, f, hf, y, rfl⟩ := K.exists_nonDegenerate σ
  obtain ⟨⟨s, hs⟩⟩ := isSplitEpi_of_epi f
  have hy : y.1 ∈ (K.skeleton (N + 1)).obj _ := by
    have e : K.map s.op (K.map f.op y.1) = y.1 := by
      rw [← Functor.map_comp_apply, ← op_comp, hs, op_id, Functor.map_id_apply]
    exact e ▸ (K.skeleton (N + 1)).map s.op h
  have hm := (K.mem_skeleton_obj_iff_of_nonDegenerate y _).1 hy
  have : ¬m < N := fun hlt => h' ((K.skeleton N).map f.op (SSet.mem_skeleton _ _ hlt))
  obtain rfl : m = N := by omega
  exact ⟨f.op, y, SimplexCategory.epi_iff_surjective.1 hf, rfl⟩

theorem toOrderHom_zero_of_surjective {n m : SimplexCategory} {f : n ⟶ m}
    (hf : Function.Surjective f.toOrderHom) : f.toOrderHom 0 = 0 := by
  obtain ⟨i, hi⟩ := hf 0
  exact Fin.le_zero_iff.1 (hi ▸ f.toOrderHom.monotone (Fin.zero_le i))

/-- The point of a degeneracy given by that of a nondegenerate simplex. -/
def degenerateValue {n : SimplexCategoryᵒᵖ} {σ : K.obj n} (θ : op ⦋N⦌ ⟶ n)
    (τ : K.nonDegenerate N) (hs : Function.Surjective θ.unop.toOrderHom) (he : σ = K.map θ τ.1) :
    (diagramSource p σ).Ring →ₐ[k] B.obj n :=
  ((B.map θ).hom.comp (g τ)).comp
    (eqToHom ((congrArg (diagramSource p) he).trans
      (diagramSource_map_of_zero p θ _ (toOrderHom_zero_of_surjective hs))) :
      diagramSource p σ ⟶ diagramSource p τ.1)

/-- The point of a degeneracy does not depend on its presentation. -/
theorem degenerateValue_eq {n : SimplexCategoryᵒᵖ} {σ : K.obj n} {θ θ' : op ⦋N⦌ ⟶ n}
    {τ τ' : K.nonDegenerate N} (hs : Function.Surjective θ.unop.toOrderHom)
    (he : σ = K.map θ τ.1) (hs' : Function.Surjective θ'.unop.toOrderHom)
    (he' : σ = K.map θ' τ'.1) :
    degenerateValue g θ τ hs he = degenerateValue g θ' τ' hs' he' := by
  induction n using Opposite.rec with
  | op n =>
  induction n using SimplexCategory.rec with
  | _ n =>
  have : Epi θ.unop := SimplexCategory.epi_iff_surjective.2 hs
  obtain rfl : θ = θ' := Quiver.Hom.unop_inj
    (K.unique_nonDegenerate_map _ θ.unop τ he θ'.unop τ' he')
  obtain rfl : τ = τ' := K.unique_nonDegenerate_simplex _ θ.unop τ he θ.unop τ' he'
  rfl

open Classical in
/-- The points of the extension. -/
def extensionValue {n : SimplexCategoryᵒᵖ} (σ : ((K.skeleton (N + 1) : K.Subcomplex) : SSet).obj n) :
    (diagramSource p σ.1).Ring →ₐ[k] B.obj n :=
  if h : σ.1 ∈ (K.skeleton N).obj n then c.value σ.1 h else
    degenerateValue g _ (exists_epi_of_mem_skeleton_succ σ.2 h).choose_spec.choose
      (exists_epi_of_mem_skeleton_succ σ.2 h).choose_spec.choose_spec.1
      (exists_epi_of_mem_skeleton_succ σ.2 h).choose_spec.choose_spec.2

theorem extensionValue_of_mem {n : SimplexCategoryᵒᵖ}
    (σ : ((K.skeleton (N + 1) : K.Subcomplex) : SSet).obj n) (h : σ.1 ∈ (K.skeleton N).obj n) :
    extensionValue c g σ = c.value σ.1 h :=
  dif_pos h

variable (hg : ∀ (τ : K.nonDegenerate N) {l : SimplexCategoryᵒᵖ} (θ : op ⦋N⦌ ⟶ l)
  (h : K.map θ τ.1 ∈ (K.skeleton N).obj l),
    (B.map θ).hom.comp (g τ) = (c.value (K.map θ τ.1) h).comp (diagramTransition p θ τ.1))

include hg in
theorem map_extensionValue_nonDegenerate (τ : K.nonDegenerate N) {l : SimplexCategoryᵒᵖ}
    (θ : op ⦋N⦌ ⟶ l) (h : K.map θ τ.1 ∈ (K.skeleton (N + 1)).obj l) :
    (B.map θ).hom.comp (g τ) =
      (extensionValue c g ⟨K.map θ τ.1, h⟩).comp (diagramTransition p θ τ.1) := by
  by_cases h' : K.map θ τ.1 ∈ (K.skeleton N).obj l
  · rw [extensionValue_of_mem c g ⟨_, h⟩ h']
    exact hg τ θ h'
  · unfold extensionValue
    simp only [dif_neg h']
    have hsurj : Function.Surjective θ.unop.toOrderHom := by
      by_contra hns
      apply h'
      cases N with
      | zero => exact absurd (fun y => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) hns
      | succ M =>
        obtain ⟨j, φ', hφ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ.unop hns
        have e : K.map φ'.op (K.map (SimplexCategory.δ j).op τ.1) = K.map θ τ.1 := by
          rw [← Functor.map_comp_apply, ← op_comp, ← hφ]; rfl
        exact e ▸ (K.skeleton _).map φ'.op (SSet.mem_skeleton _ _ (by omega))
    rw [degenerateValue_eq g _ _ hsurj rfl, degenerateValue,
      diagramTransition_of_zero p θ τ.1 (toOrderHom_zero_of_surjective hsurj)]
    have cancel : ∀ {a b : PolynomialAlgebraCat k} (e : a = b) {C : Type u} [CommRing C]
        [Algebra k C] (F : b.Ring →ₐ[k] C),
        F = (F.comp (eqToHom e : a ⟶ b)).comp (eqToHom e.symm : b ⟶ a) := by
      rintro a _ rfl C _ _ F
      rfl
    exact cancel _ _

include hg in
/-- A family on a skeleton extends to the next one by points at the nondegenerate simplices with
the faces of the family. -/
theorem exists_extension :
    ∃ c' : PointsFamilyOn p (K.skeleton (N + 1)) B,
      c'.mono (K.skeleton.monotone (Nat.le_succ N)) = c ∧
        ∀ τ : K.nonDegenerate N, c'.value τ.1 (SSet.mem_skeleton _ _ (by omega)) = g τ := by
  refine ⟨{ point := extensionValue c g, map_point := fun {n l} θ σ => ?_ },
    PointsFamily.ext (funext fun n => funext fun σ => ?_), fun τ => ?_⟩
  · show (B.map θ).hom.comp (extensionValue c g σ) =
      (extensionValue c g ⟨K.map θ σ.1, (K.skeleton (N + 1)).map θ σ.2⟩).comp
        (diagramTransition p θ σ.1)
    by_cases h : σ.1 ∈ (K.skeleton N).obj n
    · rw [extensionValue_of_mem c g σ h,
        extensionValue_of_mem c g ⟨_, (K.skeleton (N + 1)).map θ σ.2⟩ ((K.skeleton N).map θ h)]
      exact c.map_value θ σ.1 h
    · obtain ⟨θ₀, τ, hs, e⟩ := exists_epi_of_mem_skeleton_succ σ.2 h
      obtain ⟨σ, hσ⟩ := σ
      subst e
      have hmem : K.map (θ₀ ≫ θ) τ.1 ∈ (K.skeleton (N + 1)).obj l :=
        (K.skeleton (N + 1)).map _ (SSet.mem_skeleton _ _ (by omega))
      have h₁ := map_extensionValue_nonDegenerate c g hg τ θ₀ hσ
      have h₂ := map_extensionValue_nonDegenerate c g hg τ (θ₀ ≫ θ) hmem
      rw [diagramTransition_of_zero p θ₀ τ.1 (toOrderHom_zero_of_surjective hs)] at h₁
      rw [diagramTransition_comp, B.map_comp, CommAlgCat.hom_comp, AlgHom.comp_assoc, h₁,
        diagramTransition_of_zero p θ₀ τ.1 (toOrderHom_zero_of_surjective hs)] at h₂
      have key : ∀ {x : K.obj l} (hx : x = K.map θ (K.map θ₀ τ.1)) (hm : x ∈ (K.skeleton (N + 1)).obj l)
          (hm' : K.map θ (K.map θ₀ τ.1) ∈ (K.skeleton (N + 1)).obj l),
          extensionValue c g ⟨x, hm⟩ = (extensionValue c g ⟨_, hm'⟩).comp
            (eqToHom (congrArg (diagramSource p) hx) : diagramSource p x ⟶ _) := by
        rintro x rfl hm hm'
        rfl
      rw [key (Functor.map_comp_apply K θ₀ θ τ.1) hmem
        ((K.skeleton (N + 1)).map θ hσ)] at h₂
      refine comp_eqToHom_injective (diagramSource_map_of_zero p θ₀ τ.1
        (toOrderHom_zero_of_surjective hs)).symm (Eq.trans h₂ ?_)
      simp only [AlgHom.comp_assoc]
      refine congrArg (extensionValue c g _).comp ?_
      have fin : ∀ {a b x y : PolynomialAlgebraCat k} (e₁ : a = b) (f : b ⟶ x) (e₂ : x = y),
          AlgHom.comp (eqToHom e₂.symm : y ⟶ x) (eqToHom e₁ ≫ f ≫ eqToHom e₂) =
            AlgHom.comp f (eqToHom e₁ : a ⟶ b) := by
        rintro a _ x _ rfl f rfl
        show ((𝟙 _ ≫ f ≫ 𝟙 _) ≫ 𝟙 _ : a ⟶ x) = 𝟙 _ ≫ f
        simp
      exact fin _ _ _
  · exact dif_pos σ.2
  · have h := map_extensionValue_nonDegenerate c g hg τ (𝟙 _)
      (by simpa using SSet.mem_skeleton _ τ.1 (show N < N + 1 by omega))
    rw [B.map_id, CommAlgCat.hom_id, AlgHom.id_comp] at h
    rw [h, diagramTransition_of_zero p (𝟙 _) τ.1 rfl]
    have key : ∀ {x y : K _⦋N⦌} (hxy : x = y) (hx : x ∈ (K.skeleton (N + 1)).obj _)
        (hy : y ∈ (K.skeleton (N + 1)).obj _),
        extensionValue c g ⟨x, hx⟩ = (extensionValue c g ⟨y, hy⟩).comp
          (eqToHom (congrArg (diagramSource p) hxy) : diagramSource p x ⟶ diagramSource p y) := by
      rintro x y rfl hx hy
      rfl
    exact key (Functor.map_id_apply K _ τ.1).symm _ _

end extension

/-- Families on a skeleton agree when they agree on the lower one and at the nondegenerate
simplices. -/
theorem ext_skeleton {N : ℕ} {c c' : PointsFamilyOn p (K.skeleton (N + 1)) B}
    (h : c.mono (K.skeleton.monotone (Nat.le_succ N)) = c'.mono (K.skeleton.monotone (Nat.le_succ N)))
    (h' : ∀ τ : K.nonDegenerate N, c.value τ.1 (SSet.mem_skeleton _ _ (by omega)) =
      c'.value τ.1 (SSet.mem_skeleton _ _ (by omega))) : c = c' := by
  refine PointsFamily.ext (funext fun n => funext fun ⟨σ, hσ⟩ => ?_)
  show c.value σ hσ = c'.value σ hσ
  by_cases hN : σ ∈ (K.skeleton N).obj n
  · exact congrArg (fun d : PointsFamilyOn p (K.skeleton N) B => d.value σ hN) h
  · obtain ⟨θ, τ, hs, rfl⟩ := exists_epi_of_mem_skeleton_succ hσ hN
    have e := congrArg (B.map θ).hom.comp (h' τ)
    rw [c.map_value, c'.map_value,
      diagramTransition_of_zero p θ τ.1 (toOrderHom_zero_of_surjective hs)] at e
    exact comp_eqToHom_injective _ e

end PointsFamilyOn

end DerivedGeometry
