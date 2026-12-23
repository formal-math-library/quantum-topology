import Canon.AlgebraicTopology.Spectrum.Symmetric.Simplicial
import Canon.AlgebraicTopology.Spectrum.Symmetric.Simplicial.Sanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Simplicial

/-- A `k`-simplex of `Δ[1]` off `∂Δ[1]` (a surjection `[k] → [1]`), a non-degenerate
coordinate of the simplicial sphere `Sⁿ = (Δ[1]/∂Δ[1])^∧n`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
abbrev CubeInterior (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj k) : Prop :=
  t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k

/-- The `k`-simplices of the open cube, tuples in `Δ[1]ₖⁿ` with every coordinate off
`∂Δ[1]`; these are the non-base `k`-simplices of `Sⁿ = Δ[1]ⁿ/∂`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
abbrev OpenCube (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u :=
  {v : Fin n → (Δ[1] : SSet.{u}).obj k // ∀ i, CubeInterior k (v i)}

namespace OpenCube

open Classical in
/-- A tuple as a simplex of `Δ[1]ⁿ/∂`, itself if every coordinate is interior, else the
basepoint `none`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def normalize {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{u}).obj k) : Option (OpenCube.{u} n k) :=
  if h : ∀ i, CubeInterior k (v i) then Option.some ⟨v, h⟩ else none

/-- An operation on tuples applied to `Δ[1]ⁿ/∂`, the basepoint going to the basepoint.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def lift {n n' : ℕ} {k k' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
    (x : Option (OpenCube.{u} n k)) : Option (OpenCube.{u} n' k') :=
  x.bind fun v => normalize (F v.1)

/-- Concatenation `Δ[1]ₖⁿ × Δ[1]ₖᵐ → Δ[1]ₖᵖ` of interior tuples, transported along
`n + m = p`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
def append {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ} (v : OpenCube.{u} n k)
    (w : OpenCube.{u} m k) : OpenCube.{u} p k :=
  ⟨fun i => Fin.append v.1 w.1 (Fin.cast h.symm i), fun i =>
    Fin.addCases (motive := fun j => CubeInterior k (Fin.append v.1 w.1 j))
      (fun a => by simpa only [Fin.append_left] using v.2 a)
      (fun b => by simpa only [Fin.append_right] using w.2 b) (Fin.cast h.symm i)⟩

/-- The product `Sⁿ ∧ Sᵐ → Sᵖ` on `k`-simplices, concatenation of interior tuples, the
basepoint absorbing.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
def mul {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ} (x : Option (OpenCube.{u} n k))
    (y : Option (OpenCube.{u} m k)) : Option (OpenCube.{u} p k) :=
  x.bind fun v => y.map fun w => append h v w

end OpenCube

open OpenCube

/-- The simplicial sphere `Sⁿ = (Δ[1]/∂Δ[1])^∧n = Δ[1]ⁿ/∂`, with `k`-simplices the
interior tuples and the basepoint `none`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevel (n : ℕ) : SSet.{u} where
  obj k := Option (OpenCube.{u} n k)
  map θ := TypeCat.ofHom (lift fun v i => (Δ[1] : SSet.{u}).map θ (v i))
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_id_apply, TypeCat.ofHom_apply]
    simp only [Functor.map_id_apply]
    have lift_id (x : Option (OpenCube.{u} n k)) : lift id x = x := by
      cases x with
      | none => rfl
      | some v => exact (dif_pos v.2 : normalize v.1 = Option.some ⟨v.1, v.2⟩)
    exact lift_id x
  map_comp f g := by
    have lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
        (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
        (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
        (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
        (x : Option (OpenCube.{u} n k)) : lift G (lift F x) = lift (G ∘ F) x := by
      cases x with
      | none => rfl
      | some v =>
        by_cases h : ∀ i, CubeInterior k' (F v.1 i)
        · exact congrArg (lift G) (dif_pos h : normalize (F v.1) = Option.some ⟨F v.1, h⟩)
        · exact (congrArg (lift G) (dif_neg h : normalize (F v.1) = none)).trans
            (dif_neg fun h' => h (hG _ h') : normalize (G (F v.1)) = none).symm
    have interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
        (t : (Δ[1] : SSet.{u}).obj k) (h : CubeInterior k' ((Δ[1] : SSet.{u}).map θ t)) :
        CubeInterior k t :=
      fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply,
      lift_lift _ _ fun v h i => interior_of_map g _ (h i)]
    simp only [Functor.map_comp_apply]
    rfl

/-- `γ ∈ Σn` acting on `Sⁿ` by permuting coordinates, `v ↦ v ∘ γ⁻¹`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevelPerm (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    sphereLevel.{u} n ⟶ sphereLevel.{u} n where
  app k := TypeCat.ofHom (lift fun v i => v (γ.symm i))
  naturality k k' θ := by
    have lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
        (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
        (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
        (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
        (x : Option (OpenCube.{u} n k)) : lift G (lift F x) = lift (G ∘ F) x := by
      cases x with
      | none => rfl
      | some v =>
        by_cases h : ∀ i, CubeInterior k' (F v.1 i)
        · exact congrArg (lift G) (dif_pos h : normalize (F v.1) = Option.some ⟨F v.1, h⟩)
        · exact (congrArg (lift G) (dif_neg h : normalize (F v.1) = none)).trans
            (dif_neg fun h' => h (hG _ h') : normalize (G (F v.1)) = none).symm
    have interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
        (t : (Δ[1] : SSet.{u}).obj k) (h : CubeInterior k' ((Δ[1] : SSet.{u}).map θ t)) :
        CubeInterior k t :=
      fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht)
    have interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ j, CubeInterior k (v (γ.symm j)))
        (i : Fin n) : CubeInterior k (v i) := by
      simpa only [Equiv.symm_apply_apply] using h (γ i)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (lift_lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (fun v i => v (γ.symm i))
      (interior_of_perm γ) x).trans (lift_lift (fun v i => v (γ.symm i))
        (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (fun v h i => interior_of_map θ _ (h i)) x).symm

/-- The `Σn`-action on `Sⁿ` by automorphisms.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevelAction (n : ℕ) : Equiv.Perm (Fin n) →* Aut (sphereLevel.{u} n) :=
  have lift_id {k : SimplexCategoryᵒᵖ} (x : Option (OpenCube.{u} n k)) : lift id x = x := by
    cases x with
    | none => rfl
    | some v => exact (dif_pos v.2 : normalize v.1 = Option.some ⟨v.1, v.2⟩)
  have lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
      (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
      (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
      (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
      (x : Option (OpenCube.{u} n k)) : lift G (lift F x) = lift (G ∘ F) x := by
    cases x with
    | none => rfl
    | some v =>
      by_cases h : ∀ i, CubeInterior k' (F v.1 i)
      · exact congrArg (lift G) (dif_pos h : normalize (F v.1) = Option.some ⟨F v.1, h⟩)
      · exact (congrArg (lift G) (dif_neg h : normalize (F v.1) = none)).trans
          (dif_neg fun h' => h (hG _ h') : normalize (G (F v.1)) = none).symm
  have interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
      (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ j, CubeInterior k (v (γ.symm j)))
      (i : Fin n) : CubeInterior k (v i) := by
    simpa only [Equiv.symm_apply_apply] using h (γ i)
  have hc (γ δ : Equiv.Perm (Fin n)) :
      sphereLevelPerm n δ ≫ sphereLevelPerm n γ = sphereLevelPerm n (γ * δ) := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact lift_lift (fun v i => v (δ.symm i)) (fun v i => v (γ.symm i)) (interior_of_perm γ) x
  have h1 : sphereLevelPerm.{u} n 1 = 𝟙 _ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact lift_id x
  { toFun γ := { hom := sphereLevelPerm n γ, inv := sphereLevelPerm n γ⁻¹
                 hom_inv_id := by rw [hc, inv_mul_cancel, h1]
                 inv_hom_id := by rw [hc, mul_inv_cancel, h1] }
    map_one' := Iso.ext h1
    map_mul' γ δ := Iso.ext (hc γ δ).symm }

/-- `σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹`, appending the circle coordinate, `(v, t) ↦ (v₁, …, vₙ, t)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevelσ (n : ℕ) : sphereLevel.{u} n ⊗ Δ[1] ⟶ sphereLevel.{u} (n + 1) where
  app k := TypeCat.ofHom fun xt => lift (fun v => Fin.snoc (α := fun _ => _) v xt.2) xt.1
  naturality k k' θ := by
    have lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
        (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
        (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
        (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
        (x : Option (OpenCube.{u} n k)) : lift G (lift F x) = lift (G ∘ F) x := by
      cases x with
      | none => rfl
      | some v =>
        by_cases h : ∀ i, CubeInterior k' (F v.1 i)
        · exact congrArg (lift G) (dif_pos h : normalize (F v.1) = Option.some ⟨F v.1, h⟩)
        · exact (congrArg (lift G) (dif_neg h : normalize (F v.1) = none)).trans
            (dif_neg fun h' => h (hG _ h') : normalize (G (F v.1)) = none).symm
    have interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
        (t : (Δ[1] : SSet.{u}).obj k) (h : CubeInterior k' ((Δ[1] : SSet.{u}).map θ t)) :
        CubeInterior k t :=
      fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht)
    have interior_of_snoc {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (t : (Δ[1] : SSet.{u}).obj k)
        (h : ∀ j, CubeInterior k (Fin.snoc (α := fun _ => _) v t j)) (i : Fin n) :
        CubeInterior k (v i) := by
      simpa only [Fin.snoc_castSucc] using h i.castSucc
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_
    have e1 := lift_lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i))
      (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{u}).map θ t))
      (interior_of_snoc (t := (Δ[1] : SSet.{u}).map θ t)) x
    have e2 := lift_lift (fun v => Fin.snoc (α := fun _ => _) v t)
      (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (fun v h i => interior_of_map θ _ (h i)) x
    exact e1.trans (Eq.trans (congrArg (lift · x) (funext fun v => (Fin.comp_snoc _ v t).symm))
      e2.symm)

/-- `μₙ,ₘ : Sⁿ ∧ Sᵐ → Sᵖ` for `n + m = p`, concatenation of coordinates, first factor
first.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevelμ (n m p : ℕ) (h : n + m = p) :
    sphereLevel.{u} n ⊗ sphereLevel.{u} m ⟶ sphereLevel.{u} p where
  app k := TypeCat.ofHom fun xy => mul h xy.1 xy.2
  naturality k k' θ := by
    have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
        normalize v = Option.some ⟨v, h⟩ :=
      dif_pos h
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        normalize v = none :=
      dif_neg h
    have interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k)
        (h : ∀ j, CubeInterior k (Fin.append v w j)) (i : Fin n) : CubeInterior k (v i) := by
      simpa only [Fin.append_left] using h (Fin.castAdd m i)
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
      cases x <;> rfl
    have normalize_append {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k) :
        normalize (fun i => Fin.append v w (Fin.cast h.symm i)) =
          mul h (normalize v) (normalize w) := by
      subst h
      by_cases hv : ∀ i, CubeInterior k (v i)
      · by_cases hw : ∀ i, CubeInterior k (w i)
        · rw [normalize_of_interior v hv, normalize_of_interior w hw]
          exact normalize_of_interior _ _
        · rw [normalize_of_not_interior w hw]
          refine (normalize_of_not_interior _ fun h => hw fun i => ?_).trans ?_
          · simpa only [Fin.cast_eq_self, Fin.append_right] using h (Fin.natAdd n i)
          · cases normalize v <;> rfl
      · rw [normalize_of_not_interior v hv]
        exact normalize_of_not_interior _ fun h => hv (interior_of_append v w fun j => h j)
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_
    have key : mul h (lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) x)
        (lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) y) =
          lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (mul h x y) := by
      subst h
      cases x with
      | none => rfl
      | some v =>
        cases y with
        | none => exact mul_none _ _
        | some w =>
          refine Eq.trans (normalize_append rfl (fun i => (Δ[1] : SSet.{u}).map θ (v.1 i))
            (fun i => (Δ[1] : SSet.{u}).map θ (w.1 i))).symm ?_
          refine congrArg normalize (funext fun i => ?_)
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · exact (Fin.append_left _ _ a).trans (congrArg _ (Fin.append_left v.1 w.1 a)).symm
          · exact (Fin.append_right _ _ b).trans (congrArg _ (Fin.append_right v.1 w.1 b)).symm
    exact key

/-- The unit `ι₀ : S⁰ → S₀`, the non-base vertex (the empty tuple) of `Δ[1]⁰/∂`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevelι₀ : 𝟙_ SSet.{u} ⟶ sphereLevel.{u} 0 where
  app _ := TypeCat.ofHom fun _ => Option.some ⟨Fin.elim0, fun i => i.elim0⟩
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun _ => ?_
    have key : (Option.some ⟨Fin.elim0, fun i => i.elim0⟩ : Option (OpenCube.{u} 0 k')) =
        lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i))
          (Option.some ⟨Fin.elim0, fun i => i.elim0⟩) :=
      have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
          (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
          normalize v = Option.some ⟨v, h⟩ :=
        dif_pos h
      (congrArg Option.some (Subtype.ext (funext fun i => i.elim0))).trans
        (normalize_of_interior _ fun i => i.elim0).symm
    exact key

/-- The unit `ι₁ : S¹ = Δ[1]/∂Δ[1] → S₁`, the quotient map `t ↦ [t]`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevelι₁ : Δ[1] ⟶ sphereLevel.{u} 1 where
  app _ := TypeCat.ofHom fun t => normalize fun _ => t
  naturality k k' θ := by
    have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
        normalize v = Option.some ⟨v, h⟩ :=
      dif_pos h
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        normalize v = none :=
      dif_neg h
    have lift_normalize {n n' : ℕ} {k k' : SimplexCategoryᵒᵖ}
        (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
        (hF : ∀ v, (∀ j, CubeInterior k' (F v j)) → ∀ i, CubeInterior k (v i))
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) : lift F (normalize v) = normalize (F v) := by
      by_cases h : ∀ i, CubeInterior k (v i)
      · rw [normalize_of_interior v h]
        rfl
      · rw [normalize_of_not_interior v h, normalize_of_not_interior _ fun h' => h (hF v h')]
        rfl
    have interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
        (t : (Δ[1] : SSet.{u}).obj k) (h : CubeInterior k' ((Δ[1] : SSet.{u}).map θ t)) :
        CubeInterior k t :=
      fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht)
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    have key : normalize (fun _ : Fin 1 => (Δ[1] : SSet.{u}).map θ t) =
        lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (normalize fun _ => t) :=
      (lift_normalize _ (fun v h i => interior_of_map θ _ (h i)) _).symm
    exact key
/-- The simplicial symmetric sphere ring spectrum `S`: `Sₙ = Δ[1]ⁿ/∂` with `Σn` permuting
coordinates, multiplication `Sⁿ ∧ Sᵐ → Sⁿ⁺ᵐ` the concatenation of coordinates (the canonical
isomorphism, first factor first) transported to `k = n + m`, unit `ι₀` the non-base vertex of
`S⁰` and `ι₁ : Δ[1] → Δ[1]/∂Δ[1]` the quotient map.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
See more: Schwede, Symmetric spectra, Example 1.8.
Catalogue: ht-def-symmetric-ring-spectrum-3. -/
noncomputable def sphereRingSpectrum : SSet.SymmetricRingSpectrum.{u} where
  R := sphereLevel
  base _ := { app _ := TypeCat.ofHom fun _ => none }
  act := sphereLevelAction
  act_base _ _ := rfl
  μ := sphereLevelμ
  μ_base_left _ _ _ _ := rfl
  μ_base_right n m p h := by
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
      cases x <;> rfl
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ => ?_)
    exact mul_none h x
  μ_equivariant n m p h γ τ := by
    have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
        normalize v = Option.some ⟨v, h⟩ :=
      dif_pos h
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        normalize v = none :=
      dif_neg h
    have interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k)
        (h : ∀ j, CubeInterior k (Fin.append v w j)) (i : Fin n) : CubeInterior k (v i) := by
      simpa only [Fin.append_left] using h (Fin.castAdd m i)
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
      cases x <;> rfl
    have normalize_append {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k) :
        normalize (fun i => Fin.append v w (Fin.cast h.symm i)) =
          mul h (normalize v) (normalize w) := by
      subst h
      by_cases hv : ∀ i, CubeInterior k (v i)
      · by_cases hw : ∀ i, CubeInterior k (w i)
        · rw [normalize_of_interior v hv, normalize_of_interior w hw]
          exact normalize_of_interior _ _
        · rw [normalize_of_not_interior w hw]
          refine (normalize_of_not_interior _ fun h => hw fun i => ?_).trans ?_
          · simpa only [Fin.cast_eq_self, Fin.append_right] using h (Fin.natAdd n i)
          · cases normalize v <;> rfl
      · rw [normalize_of_not_interior v hv]
        exact normalize_of_not_interior _ fun h => hv (interior_of_append v w fun j => h j)
    subst h
    have hL (j : Fin n) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j) =
        Fin.castAdd m (γ.symm j) := by
      rw [Equiv.symm_apply_eq]
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    have hR (j : Fin m) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j) =
        Fin.natAdd n (τ.symm j) := by
      rw [Equiv.symm_apply_eq]
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
    have key : mul rfl (lift (fun v i => v (γ.symm i)) x) (lift (fun v i => v (τ.symm i)) y) =
        lift (fun v i => v (((finCongr rfl).permCongr (Equiv.Perm.blockSum n m (γ, τ))).symm i))
          (mul (rfl : n + m = n + m) x y) := by
      cases x with
      | none => rfl
      | some v =>
        cases y with
        | none => exact mul_none _ _
        | some w =>
          refine (normalize_append rfl _ _).symm.trans (congrArg normalize (funext fun i => ?_))
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v.1 w.1) (hL a)).trans
              (Fin.append_left v.1 w.1 _)).symm
          · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v.1 w.1) (hR b)).trans
              (Fin.append_right v.1 w.1 _)).symm
    exact key
  ι₀ := sphereLevelι₀
  ι₁ := sphereLevelι₁
  ι₁_boundary := by
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        normalize v = none :=
      dif_neg h
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun t => ?_)
    exact normalize_of_not_interior _ fun h => h 0 t.2
  μ_assoc n m p := by
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
      cases x <;> rfl
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, z⟩ => ?_)
    have key : mul rfl (mul rfl x y) z = mul (Nat.add_assoc n m p).symm x (mul rfl y z) := by
      cases x with
      | none => rfl
      | some v =>
        cases y with
        | none => rfl
        | some w =>
          cases z with
          | none => exact mul_none _ _
          | some c =>
            refine congrArg Option.some (Subtype.ext (funext fun i => ?_))
            change Fin.append (fun j => Fin.append v.1 w.1 (Fin.cast rfl j)) c.1 (Fin.cast rfl i) =
              Fin.append v.1 (fun j => Fin.append w.1 c.1 (Fin.cast rfl j))
                (Fin.cast (Nat.add_assoc n m p) i)
            simp only [Fin.cast_eq_self]
            rw [Fin.append_assoc]
            rfl
    exact key
  μ_unit_left n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨_, x⟩ => ?_)
    have key : mul (Nat.zero_add n) (Option.some ⟨Fin.elim0, fun i => i.elim0⟩) x = x := by
      cases x with
      | none => rfl
      | some v =>
        refine congrArg Option.some (Subtype.ext (funext fun i => ?_))
        change Fin.append Fin.elim0 v.1 (Fin.cast (Nat.zero_add n).symm i) = v.1 i
        rw [Fin.append_left_nil _ _ rfl]
        rfl
    exact key
  μ_unit_right n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ => ?_)
    have key : mul rfl x (Option.some ⟨Fin.elim0, fun i => i.elim0⟩) = x := by
      cases x with
      | none => rfl
      | some v =>
        refine congrArg Option.some (Subtype.ext (funext fun i => ?_))
        change Fin.append v.1 Fin.elim0 (Fin.cast rfl i) = v.1 i
        rw [Fin.append_right_nil _ _ rfl]
        rfl
    exact key
  μ_central n := by
    have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
        normalize v = Option.some ⟨v, h⟩ :=
      dif_pos h
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        normalize v = none :=
      dif_neg h
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
      cases x <;> rfl
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    have key : lift (fun v i => v ((Equiv.Perm.blockShuffle n 1).symm i))
        (mul rfl x (normalize fun _ => t)) = mul (Nat.add_comm 1 n) (normalize fun _ => t) x := by
      cases x with
      | none => exact (mul_none _ _).symm
      | some v =>
        by_cases ht : CubeInterior k t
        · rw [normalize_of_interior (fun _ : Fin 1 => t) fun _ => ht]
          refine Eq.trans ?_ (normalize_of_interior _ (append (Nat.add_comm 1 n)
            ⟨fun _ => t, fun _ => ht⟩ v).2)
          refine congrArg normalize (funext fun i => ?_)
          change Fin.append v.1 (fun _ => t) (Fin.cast rfl ((Equiv.Perm.blockShuffle n 1).symm i)) =
            Fin.append (fun _ => t) v.1 (Fin.cast (Nat.add_comm 1 n).symm i)
          obtain ⟨j, rfl⟩ := (Equiv.Perm.blockShuffle n 1).surjective i
          rw [Equiv.symm_apply_apply]
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finAddFlip_apply_castAdd,
              finCongr_apply, Fin.cast_eq_self, Fin.append_left]
            rw [show Fin.cast (Nat.add_comm 1 n).symm (Fin.cast (Nat.add_comm 1 n)
              (Fin.natAdd 1 j)) = Fin.natAdd 1 j from Fin.ext rfl, Fin.append_right]
          · simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finAddFlip_apply_natAdd,
              finCongr_apply, Fin.cast_eq_self, Fin.append_right]
            rw [show Fin.cast (Nat.add_comm 1 n).symm (Fin.cast (Nat.add_comm 1 n)
              (Fin.castAdd n j)) = Fin.castAdd n j from Fin.ext rfl, Fin.append_left]
        · rw [normalize_of_not_interior (fun _ : Fin 1 => t) fun h => ht (h 0)]
          rfl
    exact key

def boolSpectrum : SSet.SymmetricSpectrum.{0} where
  X _ := SSet.SymmetricSpectrum.Sanity.boolSSet
  base _ := { app := fun _ => TypeCat.ofHom fun _ => false }
  act _ := 1
  act_base _ _ := rfl
  σ _ := { app := fun _ => TypeCat.ofHom fun _ => false }
  σ_base _ := rfl
  σ_boundary _ := rfl
  equivariant _ m _ _ _ _ _ := by cases m <;> rfl

/-- The unit `S⁰ → B₀`, sending the non-base vertex to `true` and the basepoint to
`false` (an isomorphism of pointed simplicial sets). -/
noncomputable def unitLevelZero :
    SSet.SymmetricSpectrum.Sanity.sphereSpectrum.X 0 ⟶ boolSpectrum.X 0 where
  app _ := TypeCat.ofHom fun x => x.isSome
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    cases x with
    | none => rfl
    | some v =>
      have h (w : Fin 0 → (Δ[1] : SSet.{0}).obj k') :
          (SSet.SymmetricSpectrum.Sanity.normalize w).isSome = true := by
        rw [SSet.SymmetricSpectrum.Sanity.normalize, dif_pos fun i => i.elim0]
        rfl
      exact h (fun i => (Δ[1] : SSet.{0}).map θ (v.1 i))

/-- The levels of the unit morphism `S → B`: `unitLevelZero` at `0`, the basepoint above
(where the structure maps of `B` are trivial). -/
noncomputable def unitApp (n : ℕ) :
    SSet.SymmetricSpectrum.Sanity.sphereSpectrum.X n ⟶ boolSpectrum.X n :=
  match n with
  | 0 => unitLevelZero
  | _ + 1 => { app := fun _ => TypeCat.ofHom fun _ => false }

/-- The unit morphism of symmetric spectra of simplicial sets from the simplicial sphere spectrum
`S` (`Sₙ = Δ[1]ⁿ/∂`) to the Boolean spectrum `B`: at level `0` the isomorphism
`S⁰ ≅ {false, true}` (non-base vertex to `true`), at levels `≥ 1` the basepoint. It preserves
basepoints, is `Σn`-equivariant and commutes with the structure maps; it is not the zero map.
See more: Schwede, Symmetric spectra, Definition 3.1 (morphisms of `Sp_sS`).
Catalogue: ht-def-symmetric-spectrum-of-simplicial-sets. -/
noncomputable def sphereUnitToBool :
    SSet.SymmetricSpectrum.Hom SSet.SymmetricSpectrum.Sanity.sphereSpectrum boolSpectrum where
  app := unitApp
  base n := by cases n <;> rfl
  act n γ := by
    cases n with
    | zero =>
      obtain rfl : γ = 1 := Subsingleton.elim _ _
      rw [map_one, map_one]
      rfl
    | succ n => rfl
  σ _ := rfl

/-- Non-degeneracy: the unit morphism `S → B` is not the zero morphism; it sends the non-base
vertex of `S⁰` to the non-base vertex `true` of `B₀`. -/
theorem sphereUnitToBool_ne_zero :
    (sphereUnitToBool.app 0).app (op (SimplexCategory.mk 0))
      (Option.some ⟨Fin.elim0, fun i => i.elim0⟩) = true :=
  rfl

/-- Non-degeneracy: the unit `ι₀` of the sphere ring spectrum is not the basepoint of `S⁰`. -/
theorem sphereRingSpectrum_unit_ne_base :
    sphereRingSpectrum.{0}.ι₀ ≠ sphereRingSpectrum.{0}.base 0 := fun h => by
  have := congrArg (fun φ => φ.app (op (SimplexCategory.mk 0)) PUnit.unit) h
  exact Option.some_ne_none _ this

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Simplicial

