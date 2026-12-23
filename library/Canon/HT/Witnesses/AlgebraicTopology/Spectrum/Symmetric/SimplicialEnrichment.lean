import Canon.AlgebraicTopology.Spectrum.Symmetric.SimplicialEnrichment
import Canon.AlgebraicTopology.Spectrum.Symmetric.SimplicialEnrichment.Sanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite PointedSSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.SimplicialEnrichment

section
open Simplicial

/-- The `k`-simplices of `Δ[1]` off `∂Δ[1]` (the surjections `[k] → [1]`). -/
abbrev Interior (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{0}).obj k) : Prop :=
  t ∉ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k

/-- The `k`-simplices of the open cube, tuples with every coordinate interior. -/
abbrev OpenCube (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type :=
  {v : Fin n → (Δ[1] : SSet.{0}).obj k // ∀ i, Interior k (v i)}

open Classical in
/-- A tuple as a simplex of `Δ[1]ⁿ/∂`: itself if it is interior, else the basepoint. -/
noncomputable def normalize {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) : Option (OpenCube n k) :=
  if h : ∀ i, Interior k (v i) then Option.some ⟨v, h⟩ else none

/-- An operation on tuples that reflects interiority, applied to `Δ[1]ⁿ/∂`. -/
noncomputable def cubeLift {n n' : ℕ} {k k' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{0}).obj k) → Fin n' → (Δ[1] : SSet.{0}).obj k')
    (x : Option (OpenCube n k)) : Option (OpenCube n' k') :=
  x.bind fun v => normalize (F v.1)

/-- An interior tuple normalizes to itself. -/
theorem normalize_of {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : OpenCube n k) :
    normalize v.1 = Option.some v := by
  rw [normalize, dif_pos v.2]

/-- Lifting the identity operation is the identity. -/
theorem cubeLift_id {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : Option (OpenCube n k)) :
    cubeLift id x = x := by
  cases x with
  | none => rfl
  | some v => exact normalize_of v

/-- Lifts compose when the outer operation reflects interiority. -/
theorem cubeLift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{0}).obj k) → Fin n' → (Δ[1] : SSet.{0}).obj k')
    (G : (Fin n' → (Δ[1] : SSet.{0}).obj k') → Fin n'' → (Δ[1] : SSet.{0}).obj k'')
    (hG : ∀ v, (∀ j, Interior k'' (G v j)) → ∀ i, Interior k' (v i))
    (x : Option (OpenCube n k)) : cubeLift G (cubeLift F x) = cubeLift (G ∘ F) x := by
  cases x with
  | none => rfl
  | some v =>
    show (normalize (F v.1)).bind _ = normalize (G (F v.1))
    by_cases h : ∀ i, Interior k' (F v.1 i)
    · rw [normalize, dif_pos h]
      rfl
    · rw [normalize, dif_neg h, normalize, dif_neg fun h' => h (hG _ h')]
      rfl

/-- `∂Δ[1]` is a subcomplex, so interiority is reflected by simplicial operators. -/
theorem interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : (Δ[1] : SSet.{0}).obj k)
    (h : Interior k' ((Δ[1] : SSet.{0}).map θ t)) : Interior k t :=
  fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map θ ht)

/-- The simplicial sphere `Sⁿ = Δ[1]ⁿ/∂`, with `k`-simplices the interior tuples and a
basepoint. -/
noncomputable def sphereLevel (n : ℕ) : SSet.{0} where
  obj k := Option (OpenCube n k)
  map θ := TypeCat.ofHom (cubeLift fun v i => (Δ[1] : SSet.{0}).map θ (v i))
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_id_apply, TypeCat.ofHom_apply]
    simp only [Functor.map_id_apply]
    exact cubeLift_id x
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply,
      cubeLift_lift _ _ fun v h i => interior_of_map g _ (h i)]
    simp only [Functor.map_comp_apply]
    rfl

/-- The simplicial operators of `Sⁿ` act coordinatewise. -/
theorem sphereLevel_map_apply {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : (sphereLevel n).obj k) :
    (sphereLevel n).map θ x = cubeLift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) x :=
  rfl

/-- Permuting coordinates reflects interiority. -/
theorem interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) (h : ∀ j, Interior k (v (γ.symm j))) (i : Fin n) :
    Interior k (v i) := by
  simpa only [Equiv.symm_apply_apply] using h (γ i)

/-- `γ ∈ Σn` acts on `Sⁿ` by permuting coordinates, `v ↦ v ∘ γ⁻¹`. -/
noncomputable def sphereActHom (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    sphereLevel n ⟶ sphereLevel n where
  app k := TypeCat.ofHom (cubeLift fun v i => v (γ.symm i))
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_comp_apply, types_comp_apply, sphereLevel_map_apply, sphereLevel_map_apply]
    exact (cubeLift_lift _ _ (interior_of_perm γ) x).trans
      (cubeLift_lift _ _ (fun v h i => interior_of_map θ _ (h i)) x).symm

/-- `γ` acts on a simplex of `Sⁿ` by `v ↦ v ∘ γ⁻¹`. -/
theorem sphereActHom_app_apply (n : ℕ) (γ : Equiv.Perm (Fin n)) {k : SimplexCategoryᵒᵖ}
    (x : (sphereLevel n).obj k) :
    (sphereActHom n γ).app k x = cubeLift (fun v i => v (γ.symm i)) x :=
  rfl

/-- The coordinate action is a left action. -/
theorem sphereActHom_comp (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    sphereActHom n δ ≫ sphereActHom n γ = sphereActHom n (γ * δ) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rw [NatTrans.comp_app, types_comp_apply, sphereActHom_app_apply, sphereActHom_app_apply,
    sphereActHom_app_apply]
  exact cubeLift_lift _ _ (interior_of_perm γ) x

/-- The identity permutation acts trivially. -/
theorem sphereActHom_one (n : ℕ) : sphereActHom n 1 = 𝟙 _ := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact cubeLift_id x

/-- The `Σn`-action on `Sⁿ` by automorphisms. -/
noncomputable def sphereAction (n : ℕ) : Equiv.Perm (Fin n) →* Aut (sphereLevel n) where
  toFun γ := { hom := sphereActHom n γ, inv := sphereActHom n γ⁻¹
               hom_inv_id := by rw [sphereActHom_comp, inv_mul_cancel, sphereActHom_one]
               inv_hom_id := by rw [sphereActHom_comp, mul_inv_cancel, sphereActHom_one] }
  map_one' := Iso.ext (sphereActHom_one n)
  map_mul' γ δ := Iso.ext (sphereActHom_comp n γ δ).symm

/-- The inverse of a block sum on the first block. -/
theorem blockSum_symm_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin n) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j) =
      Fin.castAdd m (γ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]

/-- The inverse of a block sum on the second block. -/
theorem blockSum_symm_natAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j) =
      Fin.natAdd n (τ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]

/-- Appending a coordinate reflects interiority. -/
theorem interior_of_snoc {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj k)
    (t : (Δ[1] : SSet.{0}).obj k) (h : ∀ j, Interior k (Fin.snoc (α := fun _ => _) v t j))
    (i : Fin n) : Interior k (v i) := by
  simpa only [Fin.snoc_castSucc] using h i.castSucc

/-- Concatenation reflects interiority of the first block. -/
theorem interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj k)
    (w : Fin m → (Δ[1] : SSet.{0}).obj k) (h : ∀ j, Interior k (Fin.append v w j))
    (i : Fin n) : Interior k (v i) := by
  simpa only [Fin.append_left] using h (Fin.castAdd m i)

/-- `σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹`, concatenation `(v, t) ↦ (v₁, …, vₙ, t)`. -/
noncomputable def sphereσ (n : ℕ) : sphereLevel n ⊗ Δ[1] ⟶ sphereLevel (n + 1) where
  app k := TypeCat.ofHom fun xt => cubeLift (fun v => Fin.snoc (α := fun _ => _) v xt.2) xt.1
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_
    have e1 := cubeLift_lift (fun v i => (Δ[1] : SSet.{0}).map θ (v i))
      (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map θ t))
      (interior_of_snoc (t := (Δ[1] : SSet.{0}).map θ t)) x
    have e2 := cubeLift_lift (fun v => Fin.snoc (α := fun _ => _) v t)
      (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) (fun v h i => interior_of_map θ _ (h i)) x
    exact e1.trans (Eq.trans (congrArg (cubeLift · x) (funext fun v => (Fin.comp_snoc _ v t).symm))
      e2.symm)

/-- `σ` on a simplex of `Sⁿ ⊗ Δ[1]` is concatenation. -/
theorem sphereσ_app_apply (n : ℕ) {k : SimplexCategoryᵒᵖ} (x : (sphereLevel n).obj k)
    (t : (Δ[1] : SSet.{0}).obj k) :
    (sphereσ n).app k (x, t) = cubeLift (fun v => Fin.snoc (α := fun _ => _) v t) x :=
  rfl

/-- The iterated structure map of the sphere spectrum is concatenation. -/
theorem iter_sphereσ (n : ℕ) (k : SimplexCategoryᵒᵖ) : ∀ m (x : (sphereLevel n).obj k) w,
    SSet.SymmetricSpectrum.iterStructureMap sphereσ n k m x w =
      cubeLift (fun v => Fin.append v w) x := by
  intro m
  induction m with
  | zero =>
    intro x w
    exact ((congrArg (cubeLift · x) (funext fun v => funext fun i => Fin.append_left v w i)).trans
      (cubeLift_id x)).symm
  | succ m ih =>
    intro x w
    have e1 := congrArg (cubeLift fun v => Fin.snoc (α := fun _ => _) v (w (Fin.last m)))
      (ih x (Fin.init w))
    have e2 := cubeLift_lift (fun v => Fin.append v (Fin.init w))
      (fun v => Fin.snoc (α := fun _ => _) v (w (Fin.last m)))
      (interior_of_snoc (t := w (Fin.last m))) x
    exact e1.trans (e2.trans (congrArg (cubeLift · x) (funext fun v =>
      (Fin.append_snoc v (Fin.init w) (w (Fin.last m))).symm.trans
        (congrArg (Fin.append v) (Fin.snoc_init_self w)))))

/-- The simplicial sphere spectrum, `Sⁿ = Δ[1]ⁿ/∂` with `Σn` permuting coordinates and
`σ` concatenation. -/
noncomputable def sphereSpectrum : SSet.SymmetricSpectrum.{0} where
  X := sphereLevel
  base n := { app k := TypeCat.ofHom fun _ => none }
  act := sphereAction
  act_base _ _ := rfl
  σ := sphereσ
  σ_base _ := rfl
  σ_boundary n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    cases x with
    | none => rfl
    | some v =>
      refine dif_neg fun h => ?_
      have h' := h (Fin.last n)
      simp only [Fin.snoc_last] at h'
      exact h' t.2
  equivariant n m γ τ k x w := by
    rw [iter_sphereσ, iter_sphereσ]
    have e1 := cubeLift_lift (fun v i => v (γ.symm i)) (fun v => Fin.append v fun j => w (τ.symm j))
      (interior_of_append (w := fun j => w (τ.symm j))) x
    have e2 := cubeLift_lift (fun v => Fin.append v w)
      (fun v i => v ((Equiv.Perm.blockSum n m (γ, τ)).symm i))
      (interior_of_perm (Equiv.Perm.blockSum n m (γ, τ))) x
    refine e1.trans (Eq.trans (congrArg (cubeLift · x) (funext fun v => funext fun i => ?_))
      e2.symm)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v w)
        (blockSum_symm_castAdd γ τ a)).trans (Fin.append_left v w _)).symm
    · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v w)
        (blockSum_symm_natAdd γ τ b)).trans (Fin.append_right v w _)).symm

end

section
open OnePoint Topology Equiv.Perm _root_.SymmetricSpectrum

/-- `Σn` permutes the coordinates of a finite point of `Sⁿ`. -/
theorem sphereAct_coe (n : ℕ) (γ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    sphereAct n γ (x : sphere n) = ((fun i => x (γ.symm i) : Fin n → ℝ) : sphere n) :=
  rfl

/-- Concatenating permuted coordinates is permuting by the block sum. -/
theorem append_perm {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    Fin.append (fun i => a (γ.symm i)) (fun j => b (τ.symm j)) =
      fun k => Fin.append a b ((Equiv.Perm.blockSum n m (γ, τ)).symm k) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left, blockSum_symm_castAdd, Fin.append_left]
  · rw [Fin.append_right, blockSum_symm_natAdd, Fin.append_right]

/-- The structure maps `σₙ : Sⁿ ∧ S¹ ≅ Sⁿ⁺¹` of the sphere spectrum. -/
noncomputable def topSphereσ (n : ℕ) (x : sphere n) (t : sphere 1) : sphere (n + 1) :=
  sphereSmash n 1 (x, t)

/-- `σᵐ : Sⁿ ∧ Sᵐ → Sⁿ⁺ᵐ` of the sphere spectrum concatenates coordinates. -/
theorem iter_sphere (n : ℕ) : ∀ (m : ℕ) (a : Fin n → ℝ) (v : Fin m → ℝ),
    iterStructureMap (fun k => (∞ : sphere k)) topSphereσ n m (a : sphere n) (v : sphere m) =
      ((Fin.append a v : Fin (n + m) → ℝ) : sphere (n + m))
  | 0, a, v => congrArg OnePoint.some (funext fun i => (Fin.append_left a v i).symm)
  | m + 1, a, v => by
    show topSphereσ (n + m) (iterStructureMap _ topSphereσ n m (a : sphere n)
      ((Fin.init v : Fin m → ℝ) : sphere m)) ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1) = _
    rw [iter_sphere n m a (Fin.init v)]
    show ((Fin.append (Fin.append a (Fin.init v)) (fun _ : Fin 1 => v (Fin.last m)) :
      Fin (n + m + 1) → ℝ) : sphere (n + m + 1)) = _
    rw [Fin.append_right_eq_snoc, ← Fin.append_snoc, Fin.snoc_init_self]

/-- `σᵐ(x, ∞) = ∞` in the sphere spectrum. -/
theorem iter_sphere_infty (n m : ℕ) (x : sphere n) :
    iterStructureMap (fun k => (∞ : sphere k)) topSphereσ n m x ∞ = ∞ := by
  cases m <;> rfl

/-- `σᵐ(∞, p) = ∞` in the sphere spectrum. -/
theorem iter_sphere_base (n : ℕ) : ∀ (m : ℕ) (p : sphere m),
    iterStructureMap (fun k => (∞ : sphere k)) topSphereσ n m ∞ p = ∞
  | 0, p => by cases p <;> rfl
  | m + 1, p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe v =>
      show topSphereσ (n + m) (iterStructureMap _ topSphereσ n m ∞ _) _ = ∞
      rw [iter_sphere_base n m]
      rfl

/-- The sphere data `Sⁿ`, `σₙ : Sⁿ ∧ S¹ ≅ Sⁿ⁺¹`, coordinate permutations satisfy the
equivariance law: every `σᵐ : Sⁿ ∧ Sᵐ → Sⁿ⁺ᵐ` is `Σn × Σm`-equivariant. -/
theorem sphere_equivariant (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (x : sphere n) (p : sphere m) :
    iterStructureMap (fun k => (∞ : sphere k)) topSphereσ n m (sphereAct n γ x) (sphereAct m τ p) =
      sphereAct (n + m) (blockSum n m (γ, τ))
        (iterStructureMap (fun k => (∞ : sphere k)) topSphereσ n m x p) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [show sphereAct m τ ∞ = ∞ from rfl, iter_sphere_infty, iter_sphere_infty]
    rfl
  | coe v =>
    induction x using OnePoint.rec with
    | infty =>
      rw [show sphereAct n γ ∞ = ∞ from rfl, iter_sphere_base, iter_sphere_base]
      rfl
    | coe a =>
      rw [sphereAct_coe, sphereAct_coe, iter_sphere, iter_sphere, sphereAct_coe, append_perm]

/-- The sphere spectrum, `Sₙ = Sⁿ` with `σₙ : Sⁿ ∧ S¹ ≅ Sⁿ⁺¹` and `Σn` permuting
coordinates, is a symmetric spectrum. -/
noncomputable def topSphereSpectrum : SymmetricSpectrum.{0} where
  X := sphere
  cg _ := inferInstance
  wh _ _ f := (isCompact_range f.continuous).isClosed
  base _ := ∞
  act := sphereAct
  act_base _ _ := rfl
  σ := topSphereσ
  kcont_σ n := Continuous.continuousGeneratedBy (sphereSmash n 1).continuous
  σ_base _ _ := rfl
  σ_infty _ x := by cases x <;> rfl
  equivariant := sphere_equivariant

end

section
open Simplicial

universe u

variable (X : SSet.SymmetricSpectrum.{u}) (K : PointedSSet.{u})

/-- Postcomposition `Map_{S∗}(K, Xₙ) → Map_{S∗}(K, Xₙ)` with a based self-map `g`. -/
def postcomp (n : ℕ) (g : X.X n ⟶ X.X n) (hg : X.base n ≫ g = X.base n) :
    mappingSpaceObj K (X.level n) ⟶ mappingSpaceObj K (X.level n) where
  app k := ↾fun f => ⟨f.1 ≫ g, by
    have hf : K.hom ▷ _ ≫ f.1 = toUnit _ ≫ X.base n := f.2
    change K.hom ▷ _ ≫ f.1 ≫ g = toUnit _ ≫ X.base n
    rw [reassoc_of% hf, hg]⟩
  naturality _ _ θ := by
    ext f
    refine Subtype.ext ?_
    change (K.right ◁ SSet.stdSimplex.map θ.unop ≫ f.1) ≫ g =
      K.right ◁ SSet.stdSimplex.map θ.unop ≫ f.1 ≫ g
    exact Category.assoc _ _ _

/-- Postcomposition on simplices. -/
theorem postcomp_app_val (n : ℕ) (g : X.X n ⟶ X.X n) (hg : X.base n ≫ g = X.base n)
    (k : SimplexCategoryᵒᵖ) (f : (mappingSpaceObj K (X.level n)).obj k) :
    ((postcomp X K n g hg).app k f).1 = f.1 ≫ g :=
  rfl

/-- Postcomposition respects composites. -/
theorem postcomp_comp (n : ℕ) (g g' : X.X n ⟶ X.X n) (hg : X.base n ≫ g = X.base n)
    (hg' : X.base n ≫ g' = X.base n) (hgg : X.base n ≫ g ≫ g' = X.base n) :
    postcomp X K n g hg ≫ postcomp X K n g' hg' = postcomp X K n (g ≫ g') hgg := by
  ext k f
  exact Subtype.ext (Category.assoc _ _ _)

/-- Postcomposition with the identity. -/
theorem postcomp_id (n : ℕ) : postcomp X K n (𝟙 _) (Category.comp_id _) = 𝟙 _ := by
  ext k f
  exact Subtype.ext (Category.comp_id _)

/-- `f ≫ e ≫ e⁻¹ = f`. -/
theorem comp_hom_inv {A B : SSet.{u}} (f : A ⟶ B) (e : B ≅ B) : (f ≫ e.hom) ≫ e.inv = f := by
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `f ≫ e⁻¹ ≫ e = f`. -/
theorem comp_inv_hom {A B : SSet.{u}} (f : A ⟶ B) (e : B ≅ B) : (f ≫ e.inv) ≫ e.hom = f := by
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `σ ∈ Σₙ` acting on `Map_{S∗}(K, Xₙ)` by postcomposition. -/
def powerAct (n : ℕ) : Equiv.Perm (Fin n) →* Aut (mappingSpaceObj K (X.level n)) where
  toFun γ :=
    { hom := postcomp X K n (X.act n γ).hom (X.act_base n γ)
      inv := postcomp X K n (X.act n γ).inv ((Iso.comp_inv_eq _).2 (X.act_base n γ).symm)
      hom_inv_id := by
        ext k f
        refine Subtype.ext ?_
        change (f.1 ≫ (X.act n γ : X.X n ≅ X.X n).hom) ≫ (X.act n γ : X.X n ≅ X.X n).inv = f.1
        exact comp_hom_inv _ _
      inv_hom_id := by
        ext k f
        refine Subtype.ext ?_
        change (f.1 ≫ (X.act n γ : X.X n ≅ X.X n).inv) ≫ (X.act n γ : X.X n ≅ X.X n).hom = f.1
        exact comp_inv_hom _ _ }
  map_one' := Iso.ext (by
    ext k f
    refine Subtype.ext ?_
    change f.1 ≫ (X.act n 1).hom = f.1
    rw [map_one]
    exact Category.comp_id _)
  map_mul' γ δ := Iso.ext (by
    ext k f
    refine Subtype.ext ?_
    change f.1 ≫ (X.act n (γ * δ)).hom = (f.1 ≫ (X.act n δ).hom) ≫ (X.act n γ).hom
    rw [map_mul, Aut.Aut_mul_def]
    exact (Category.assoc _ _ _).symm)

/-- `σₙ(∗, t) = ∗`, for a family `t` of `1`-simplices. -/
theorem lift_base_σ {A : SSet.{u}} (s : A ⟶ Δ[1]) (n : ℕ) :
    lift (toUnit A ≫ X.base n) s ≫ X.σ n = toUnit A ≫ X.base (n + 1) := by
  rw [← lift_whiskerRight, Category.assoc, X.σ_base, ← Category.assoc]
  congr 1

/-- `σₙ(x, t) = ∗` for `t` on `∂Δ[1]`. -/
theorem lift_boundary_σ (n : ℕ) {A B : SSet.{u}} (f : A ⟶ X.X n) (g : A ⟶ B) (s : B ⟶ ∂Δ[1]) :
    lift f (g ≫ s ≫ (∂Δ[1]).ι) ≫ X.σ n = toUnit A ≫ X.base (n + 1) := by
  rw [← Category.assoc, ← lift_whiskerLeft, Category.assoc, X.σ_boundary, ← Category.assoc]
  congr 1

/-- Naturality of `σ(f, t) = σₙ ∘ (f, t)` in the simplex degree. -/
theorem powerσ_nat (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (f : K.right ⊗ SSet.stdSimplex.obj k.unop ⟶ X.X n) (t : (Δ[1] : SSet.{u}).obj k) :
    lift (K.right ◁ SSet.stdSimplex.map θ.unop ≫ f)
        (snd _ _ ≫ (SSet.yonedaEquiv (n := k'.unop)).symm ((Δ[1] : SSet.{u}).map θ t)) ≫
        X.σ n =
      K.right ◁ SSet.stdSimplex.map θ.unop ≫
        lift f (snd _ _ ≫ (SSet.yonedaEquiv (n := k.unop)).symm t) ≫ X.σ n := by
  rw [← Category.assoc (K.right ◁ _)]
  congr 1

/-- Two simplices of `Map_{S∗}(K, Y)` agree if they agree on every simplex. -/
theorem simplex_ext {Y : PointedSSet.{u}} {k : SimplexCategoryᵒᵖ}
    (f g : (mappingSpaceObj K Y).obj k)
    (h : ∀ j (cs : (K.right ⊗ SSet.stdSimplex.obj k.unop).obj j),
      (simplexHom f).app j cs = (simplexHom g).app j cs) : f = g := by
  apply Subtype.ext
  change simplexHom f = simplexHom g
  ext j cs
  exact h j cs

/-- The structure map `σ(f, t) = σₙ ∘ (f, t) : K × Δ[k] → Xₙ₊₁` of `X^K`. -/
def powerσ (n : ℕ) :
    mappingSpaceObj K (X.level n) ⊗ Δ[1] ⟶ mappingSpaceObj K (X.level (n + 1)) where
  app k := ↾fun p => ⟨lift p.1.1 (snd _ _ ≫ (SSet.yonedaEquiv (n := k.unop)).symm p.2) ≫ X.σ n,
    by
      have hf : K.hom ▷ _ ≫ p.1.1 = toUnit _ ≫ X.base n := p.1.2
      change K.hom ▷ _ ≫ lift p.1.1 (snd _ _ ≫ _) ≫ X.σ n = toUnit _ ≫ X.base (n + 1)
      rw [← Category.assoc, comp_lift, hf, whiskerRight_snd_assoc]
      exact lift_base_σ X _ n⟩
  naturality k k' θ := by
    ext p
    refine Subtype.ext ?_
    exact powerσ_nat X K n θ p.1.1 p.2

/-- The iterated structure map of `X^K` on a simplex `(c, s)` of `K × Δ[k]` is the
iterated structure map of `X` on `(f(c, s), v(s))`. -/
theorem powerIter_app (n : ℕ) (k : SimplexCategoryᵒᵖ) (m : ℕ)
    (f : (mappingSpaceObj K (X.level n)).obj k) (v : Fin m → (Δ[1] : SSet.{u}).obj k)
    (j : SimplexCategoryᵒᵖ) (cs : (K.right ⊗ SSet.stdSimplex.obj k.unop).obj j) :
    (simplexHom (SSet.SymmetricSpectrum.iterStructureMap (powerσ X K) n k m f v)).app j cs =
      SSet.SymmetricSpectrum.iterStructureMap X.σ n j m ((simplexHom f).app j cs)
        (fun i => ((SSet.yonedaEquiv (n := k.unop)).symm (v i)).app j cs.2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (X.σ (n + m)).app j
      ((simplexHom (SSet.SymmetricSpectrum.iterStructureMap (powerσ X K) n k m f
        (Fin.init v))).app j cs,
        ((SSet.yonedaEquiv (n := k.unop)).symm (v (Fin.last m))).app j cs.2) = _
    rw [ih]
    rfl

/-- The power spectrum `X^K`: levels `Map_{S∗}(K, Xₙ)`, `Σₙ` acting by postcomposition and
`σ(f, t) = σₙ ∘ (f, t)`.  -/
def powerSpectrum : SSet.SymmetricSpectrum.{u} where
  X n := mappingSpaceObj K (X.level n)
  base n := (mappingSpace K (X.level n)).hom
  act := powerAct X K
  act_base n γ := by
    ext k ⟨⟩
    refine Subtype.ext ?_
    change (toUnit _ ≫ X.base n) ≫ (X.act n γ).hom = toUnit _ ≫ X.base n
    rw [Category.assoc, X.act_base]
  σ := powerσ X K
  σ_base n := by
    ext k ⟨⟨⟩, t⟩
    refine Subtype.ext ?_
    change lift (toUnit _ ≫ X.base n) (snd _ _ ≫ _) ≫ X.σ n = toUnit _ ≫ X.base (n + 1)
    exact lift_base_σ X _ n
  σ_boundary n := by
    ext k ⟨f, t⟩
    refine Subtype.ext ?_
    change lift f.1 (snd _ _ ≫ (SSet.yonedaEquiv (n := k.unop)).symm ((∂Δ[1]).ι.app k t)) ≫
      X.σ n = toUnit _ ≫ X.base (n + 1)
    have hy : (SSet.yonedaEquiv (n := k.unop)).symm ((∂Δ[1]).ι.app k t) =
        (SSet.yonedaEquiv (n := k.unop)).symm t ≫ (∂Δ[1]).ι :=
      SSet.yonedaEquiv.symm_apply_eq.2 (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
    rw [hy]
    exact lift_boundary_σ X n _ _ _
  equivariant n m γ τ k f v := by
    refine simplex_ext K _ _ fun j cs => ?_
    rw [powerIter_app]
    change _ = ((X.act (n + m) _).hom).app j
      ((simplexHom (SSet.SymmetricSpectrum.iterStructureMap (powerσ X K) n k m f v)).app j cs)
    rw [powerIter_app]
    exact X.equivariant n m γ τ j ((simplexHom f).app j cs)
      (fun i => ((SSet.yonedaEquiv (n := k.unop)).symm (v i)).app j cs.2)

/-- `X^K` is a power of `X` by `K`: its levels are `Map_{S∗}(K, Xₙ)` on the nose. -/
def power : SSet.SymmetricSpectrum.Power X K where
  spectrum := powerSpectrum X K
  iso _ := Iso.refl _
  act _ _ _ _ := rfl
  σ _ _ _ _ := rfl

end

section
open Simplicial

/-- Example of an `S∗`-natural transformation: the identity S∗-natural transformation of the
identity S∗-functor of `S∗` (HSS Definition 1.2.8). -/
def idSNatTransModel :
    PointedSimplicialNatTrans SimplicialEnrichment.Sanity.idSFunctor.{0}
      SimplicialEnrichment.Sanity.idSFunctor.{0} :=
  SimplicialEnrichment.Sanity.idSNatTrans _

/-- Example of a prolongation: the prolongation of the simplicial sphere spectrum `𝕊`
along the identity S∗-functor, `𝕊` itself with `(R𝕊)ₙ = Sⁿ` (HSS Definition 1.2.9). -/
def sphereProlongation :
    SimplicialEnrichment.Sanity.idSFunctor.{0}.Prolongation sphereSpectrum where
  spectrum := sphereSpectrum
  iso n := Iso.refl (sphereSpectrum.level n)
  act n γ := by
    simp only [SimplicialEnrichment.Sanity.idSFunctor, Functor.id_obj, Under.mk_right,
      Iso.refl_hom, Under.id_right, Category.comp_id, Functor.id_map, Under.homMk_right,
      Category.id_comp]
  σ n := by
    change sphereSpectrum.σ n ≫ 𝟙 _ = (𝟙 (sphereSpectrum.X n) ▷ Δ[1]) ≫ sphereSpectrum.σ n
    simp only [Category.comp_id, id_whiskerRight, Category.id_comp]

/-- Example of a power: the loop spectrum `𝕊^{S¹}` of the simplicial sphere spectrum, the power
by the simplicial circle `S¹ = Δ[1]/∂Δ[1]`, with levels `Map_{S∗}(S¹, Sⁿ)` (HSS §1.3). -/
def sphereLoopPower : SSet.SymmetricSpectrum.Power sphereSpectrum PointedSSet.circle.{0} :=
  power sphereSpectrum PointedSSet.circle

/-- Example for mapping spaces: the constant homotopy `𝕊 ∧ Δ[1]₊ → 𝕊` at the identity of the
simplicial sphere spectrum, the projection `Sⁿ × Δ[1] → Sⁿ` in each level — a `1`-simplex of
`Map_{Sp^Σ}(𝕊, 𝕊)` (HSS §1.3). -/
def sphereConstHomotopy :
    SSet.SymmetricSpectrum.HalfSmashHom sphereSpectrum Δ[1] sphereSpectrum where
  app _ := fst _ _
  base n := by
    rw [whiskerRight_fst]
    congr 1
  act _ _ := whiskerRight_fst _ _
  σ n := by
    rw [whiskerRight_fst, lift_fst_assoc]
    congr 1

end

section
open _root_.SymmetricSpectrum

/-- Example for `Hom_S(X, Y)`: the identity of the topological sphere spectrum `𝕊` as a point of
`Hom_S(𝕊, 𝕊)₀ = C_{Sp^Σ}(𝕊, 𝕊)` (HSS p. 67), with components `Sᵏ → S⁰⁺ᵏ` the identity up to
`0 + k = k`. -/
def sphereIdShiftHom : ShiftHom topSphereSpectrum topSphereSpectrum 0 where
  toSeqShiftHom :=
    { app k := SimplicialEnrichment.Sanity.castLevel _ (Nat.zero_add k).symm
      base k := SimplicialEnrichment.Sanity.castLevel_base _ _
      act k γ x := by
        rw [SimplicialEnrichment.Sanity.castLevel_act,
          SimplicialEnrichment.Sanity.blockSum_zero_left] }
  comm_σ k x t := SimplicialEnrichment.Sanity.castLevel_σ _ _ x t

/-- Example for `Hom_Σ(X, Y)`: the identity of the topological sphere spectrum `𝕊` as a point of
`Hom_Σ(𝕊, 𝕊)₀`, the family of identities `Sᵏ → S⁰⁺ᵏ` (HSS p. 67). -/
def sphereIdSeqShiftHom : SeqShiftHom topSphereSpectrum topSphereSpectrum 0 :=
  sphereIdShiftHom.toSeqShiftHom

end

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.SimplicialEnrichment
