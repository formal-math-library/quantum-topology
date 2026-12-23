import Canon.AlgebraicTopology.Spectrum.Symmetric.Simplicial

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite OnePoint

namespace SSet.SymmetricSpectrum.Sanity

/-- The point `(2/3, 1/3)` of the topological 1-simplex. -/
noncomputable def twoThirds : _root_.stdSimplex ℝ (Fin 2) :=
  ⟨![2 / 3, 1 / 3], Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, by norm_num [Fin.sum_univ_two]⟩

/-- The barycentre `(1/2, 1/2)` of the topological 1-simplex. -/
noncomputable def half : _root_.stdSimplex ℝ (Fin 2) :=
  ⟨![1 / 2, 1 / 2], Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, by norm_num [Fin.sum_univ_two]⟩

/-- Characterisation: `t` is `(x, y) ↦ x/y - y/x` on the open 1-simplex and `∞` on its two ends. -/
theorem circleToSphere_eq (p : _root_.stdSimplex ℝ (Fin 2)) : circleToSphere p =
    if h : 0 < p.1 0 ∧ 0 < p.1 1 then
      ((fun _ => stdSimplex.openHomeomorphReal ⟨p, h⟩ : Fin 1 → ℝ) : sphere 1)
    else ∞ :=
  rfl

/-- Characterisation: the comparison sends a point of the open cube to its coordinates
`xᵢ/yᵢ - yᵢ/xᵢ` in order, and the boundary to `∞`. -/
theorem sphereComparison_mk (m : ℕ) (p : Fin (m + 1) → _root_.stdSimplex ℝ (Fin 2)) :
    sphereComparison m (Quotient.mk _ p) = if h : ∀ i, 0 < (p i).1 0 ∧ 0 < (p i).1 1 then
      ((fun i => stdSimplex.openHomeomorphReal ⟨p i, h i⟩ : Fin (m + 1) → ℝ) : sphere (m + 1))
    else ∞ :=
  rfl

/-- The point spectrum, every level the terminal simplicial set. -/
def pointSpectrum : SSet.SymmetricSpectrum.{0} where
  X _ := 𝟙_ SSet
  base _ := 𝟙 _
  act _ := 1
  act_base _ _ := toUnit_unique _ _
  σ _ := toUnit _
  σ_base _ := toUnit_unique _ _
  σ_boundary _ := toUnit_unique _ _
  equivariant _ _ _ _ _ _ _ := rfl

/-- The constant simplicial set on `Bool`. -/
def boolSSet : SSet.{0} := (Functor.const _).obj Bool

/-- The symmetric ring spectrum with every level the discrete `{false, true}` based at
`false`, trivial actions, multiplication `and`, unit `true` and `ι₁` constant at the base. -/
def boolRing : SSet.SymmetricRingSpectrum.{0} where
  R _ := boolSSet
  base _ := { app := fun _ => TypeCat.ofHom fun _ => false }
  act _ := 1
  act_base _ _ := rfl
  μ _ _ _ _ := { app := fun _ => TypeCat.ofHom fun p => p.1 && p.2 }
  μ_base_left _ _ _ _ := rfl
  μ_base_right _ _ _ _ := by ext k ⟨x, _⟩; cases x <;> rfl
  μ_equivariant _ _ _ _ _ _ := rfl
  ι₀ := { app := fun _ => TypeCat.ofHom fun _ => true }
  ι₁ := { app := fun _ => TypeCat.ofHom fun _ => false }
  ι₁_boundary := rfl
  μ_assoc _ _ _ := by ext k ⟨⟨x, y⟩, z⟩; cases x <;> rfl
  μ_unit_left _ := rfl
  μ_unit_right _ := by ext k ⟨x, _⟩; cases x <;> rfl
  μ_central _ := by ext k ⟨x, _⟩; cases x <;> rfl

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
noncomputable def lift {n n' : ℕ} {k k' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{0}).obj k) → Fin n' → (Δ[1] : SSet.{0}).obj k')
    (x : Option (OpenCube n k)) : Option (OpenCube n' k') :=
  x.bind fun v => normalize (F v.1)

/-- An interior tuple normalizes to itself. -/
theorem normalize_of {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : OpenCube n k) :
    normalize v.1 = Option.some v := by
  rw [normalize, dif_pos v.2]

/-- Lifting the identity operation is the identity. -/
theorem lift_id {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : Option (OpenCube n k)) :
    lift id x = x := by
  cases x with
  | none => rfl
  | some v => exact normalize_of v

/-- Lifts compose when the outer operation reflects interiority. -/
theorem lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{0}).obj k) → Fin n' → (Δ[1] : SSet.{0}).obj k')
    (G : (Fin n' → (Δ[1] : SSet.{0}).obj k') → Fin n'' → (Δ[1] : SSet.{0}).obj k'')
    (hG : ∀ v, (∀ j, Interior k'' (G v j)) → ∀ i, Interior k' (v i))
    (x : Option (OpenCube n k)) : lift G (lift F x) = lift (G ∘ F) x := by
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
  map θ := TypeCat.ofHom (lift fun v i => (Δ[1] : SSet.{0}).map θ (v i))
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_id_apply, TypeCat.ofHom_apply]
    simp only [Functor.map_id_apply]
    exact lift_id x
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply,
      lift_lift _ _ fun v h i => interior_of_map g _ (h i)]
    simp only [Functor.map_comp_apply]
    rfl

/-- The simplicial operators of `Sⁿ` act coordinatewise. -/
theorem sphereLevel_map_apply {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : (sphereLevel n).obj k) :
    (sphereLevel n).map θ x = lift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) x :=
  rfl

/-- Permuting coordinates reflects interiority. -/
theorem interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) (h : ∀ j, Interior k (v (γ.symm j))) (i : Fin n) :
    Interior k (v i) := by
  simpa only [Equiv.symm_apply_apply] using h (γ i)

/-- `γ ∈ Σn` acts on `Sⁿ` by permuting coordinates, `v ↦ v ∘ γ⁻¹`. -/
noncomputable def sphereActHom (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    sphereLevel n ⟶ sphereLevel n where
  app k := TypeCat.ofHom (lift fun v i => v (γ.symm i))
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_comp_apply, types_comp_apply, sphereLevel_map_apply, sphereLevel_map_apply]
    exact (lift_lift _ _ (interior_of_perm γ) x).trans
      (lift_lift _ _ (fun v h i => interior_of_map θ _ (h i)) x).symm

/-- `γ` acts on a simplex of `Sⁿ` by `v ↦ v ∘ γ⁻¹`. -/
theorem sphereActHom_app_apply (n : ℕ) (γ : Equiv.Perm (Fin n)) {k : SimplexCategoryᵒᵖ}
    (x : (sphereLevel n).obj k) :
    (sphereActHom n γ).app k x = lift (fun v i => v (γ.symm i)) x :=
  rfl

/-- The coordinate action is a left action. -/
theorem sphereActHom_comp (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    sphereActHom n δ ≫ sphereActHom n γ = sphereActHom n (γ * δ) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rw [NatTrans.comp_app, types_comp_apply, sphereActHom_app_apply, sphereActHom_app_apply,
    sphereActHom_app_apply]
  exact lift_lift _ _ (interior_of_perm γ) x

/-- The identity permutation acts trivially. -/
theorem sphereActHom_one (n : ℕ) : sphereActHom n 1 = 𝟙 _ := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact lift_id x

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
  app k := TypeCat.ofHom fun xt => lift (fun v => Fin.snoc (α := fun _ => _) v xt.2) xt.1
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_
    have e1 := lift_lift (fun v i => (Δ[1] : SSet.{0}).map θ (v i))
      (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map θ t))
      (interior_of_snoc (t := (Δ[1] : SSet.{0}).map θ t)) x
    have e2 := lift_lift (fun v => Fin.snoc (α := fun _ => _) v t)
      (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) (fun v h i => interior_of_map θ _ (h i)) x
    exact e1.trans (Eq.trans (congrArg (lift · x) (funext fun v => (Fin.comp_snoc _ v t).symm))
      e2.symm)

/-- `σ` on a simplex of `Sⁿ ⊗ Δ[1]` is concatenation. -/
theorem sphereσ_app_apply (n : ℕ) {k : SimplexCategoryᵒᵖ} (x : (sphereLevel n).obj k)
    (t : (Δ[1] : SSet.{0}).obj k) :
    (sphereσ n).app k (x, t) = lift (fun v => Fin.snoc (α := fun _ => _) v t) x :=
  rfl

/-- The iterated structure map of the sphere spectrum is concatenation. -/
theorem iter_sphereσ (n : ℕ) (k : SimplexCategoryᵒᵖ) : ∀ m (x : (sphereLevel n).obj k) w,
    SSet.SymmetricSpectrum.iterStructureMap sphereσ n k m x w =
      lift (fun v => Fin.append v w) x := by
  intro m
  induction m with
  | zero =>
    intro x w
    exact ((congrArg (lift · x) (funext fun v => funext fun i => Fin.append_left v w i)).trans
      (lift_id x)).symm
  | succ m ih =>
    intro x w
    have e1 := congrArg (lift fun v => Fin.snoc (α := fun _ => _) v (w (Fin.last m)))
      (ih x (Fin.init w))
    have e2 := lift_lift (fun v => Fin.append v (Fin.init w))
      (fun v => Fin.snoc (α := fun _ => _) v (w (Fin.last m)))
      (interior_of_snoc (t := w (Fin.last m))) x
    exact e1.trans (e2.trans (congrArg (lift · x) (funext fun v =>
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
    have e1 := lift_lift (fun v i => v (γ.symm i)) (fun v => Fin.append v fun j => w (τ.symm j))
      (interior_of_append (w := fun j => w (τ.symm j))) x
    have e2 := lift_lift (fun v => Fin.append v w)
      (fun v i => v ((Equiv.Perm.blockSum n m (γ, τ)).symm i))
      (interior_of_perm (Equiv.Perm.blockSum n m (γ, τ))) x
    refine e1.trans (Eq.trans (congrArg (lift · x) (funext fun v => funext fun i => ?_)) e2.symm)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v w)
        (blockSum_symm_castAdd γ τ a)).trans (Fin.append_left v w _)).symm
    · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v w)
        (blockSum_symm_natAdd γ τ b)).trans (Fin.append_right v w _)).symm

/-- The topological point spectrum, every level `PUnit`. -/
def pointTop : _root_.SymmetricSpectrum.{0} where
  X _ := PUnit
  cg _ := inferInstance
  wh _ _ f := (isCompact_range f.continuous).isClosed
  base _ := PUnit.unit
  act _ := 1
  act_base _ _ := rfl
  σ _ _ _ := PUnit.unit
  kcont_σ _ := Continuous.continuousGeneratedBy continuous_const
  σ_base _ _ := rfl
  σ_infty _ _ := rfl
  equivariant _ _ _ _ _ _ := rfl

open Simplicial in
/-- Characterisation: a structure map sends every `(x, t)` with `t ∈ ∂Δ[1]` (either end of the
circle) to the basepoint. -/
theorem σ_boundary_simplex (E : SSet.SymmetricSpectrum.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (E.X n).obj k) (t : (∂Δ[1] : SSet).obj k) :
    (E.σ n).app k ⟨x, t.1⟩ = (E.base (n + 1)).app k PUnit.unit :=
  congrArg (fun φ => φ.app k ⟨x, t⟩) (E.σ_boundary n)

/-- Degenerate: the point (every level `Δ[0]`-like terminal simplicial set) is a symmetric
spectrum of simplicial sets. -/
theorem point_isSpectrum : Nonempty SSet.SymmetricSpectrum.{0} := ⟨pointSpectrum⟩

/-- The simplicial sphere spectrum, with levels `Sⁿ = Δ[1]ⁿ/∂` (interior tuples plus the
basepoint), `Σn` permuting coordinates by `v ↦ v ∘ γ⁻¹` and `σ` concatenation
`(v, t) ↦ (v₁, …, vₙ, t)`, is a symmetric spectrum of simplicial sets: its `equivariant` field
is the check of the `Σn × Σm` block-sum convention. -/
theorem sphere_isSpectrum : ∃ E : SSet.SymmetricSpectrum.{0}, E.X = sphereLevel ∧
    (∀ n γ, HEq (E.act n γ).hom (sphereActHom n γ)) ∧ ∀ n, HEq (E.σ n) (sphereσ n) :=
  ⟨sphereSpectrum, rfl, fun _ _ => HEq.rfl, fun _ => HEq.rfl⟩

/-- Characterisation: swapping the two circle coordinates of `σ² : Xₙ ∧ S¹ ∧ S¹ → Xₙ₊₂` is the
action of the block sum `1 + (1 2)` (the `Σ₂` part of the equivariance). -/
theorem σ_two_swap (E : SSet.SymmetricSpectrum.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (E.X n).obj k) (v : Fin 2 → (Δ[1] : SSet.{0}).obj k) :
    (E.σ (n + 1)).app k ⟨(E.σ n).app k ⟨x, v 1⟩, v 0⟩ =
      (E.act (n + 2) (Equiv.Perm.blockSum n 2 (1, Equiv.swap 0 1))).hom.app k
        ((E.σ (n + 1)).app k ⟨(E.σ n).app k ⟨x, v 0⟩, v 1⟩) := by
  have h := E.equivariant n 2 1 (Equiv.swap 0 1) k x v
  rw [map_one] at h
  exact h

/-- Non-degeneracy: the discrete Boolean ring spectrum is a symmetric ring spectrum whose unit
vertex `ι₀` is not the basepoint. -/
theorem boolRing_unit_ne_base : boolRing.ι₀ ≠ boolRing.base 0 := fun h => by
  have := congrArg (fun φ => φ.app (op (SimplexCategory.mk 0)) PUnit.unit) h
  exact Bool.noConfusion this

open Simplicial in
/-- Characterisation: the structure maps `σₙ = μₙ,₁ ∘ (Rₙ ∧ ι₁)` of a ring spectrum kill
`Rₙ ⊗ ∂Δ[1]`, so they are defined on `Rₙ ∧ S¹`. -/
theorem ring_σ_boundary (R : SSet.SymmetricRingSpectrum.{0}) (n : ℕ) :
    (R.R n ◁ (∂Δ[1]).ι) ≫ (R.R n ◁ R.ι₁) ≫ R.μ n 1 (n + 1) rfl = toUnit _ ≫ R.base (n + 1) := by
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, R.ι₁_boundary,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, R.μ_base_right, ← Category.assoc,
    toUnit_unique ((R.R n ◁ toUnit _) ≫ toUnit _) (toUnit _)]

/-- `t(2/3, 1/3) = 2 - 1/2 = 3/2`. -/
theorem circleToSphere_twoThirds :
    circleToSphere twoThirds = ((fun _ => (3 / 2 : ℝ) : Fin 1 → ℝ) : sphere 1) := by
  have h : 0 < twoThirds.1 0 ∧ 0 < twoThirds.1 1 := by norm_num [twoThirds]
  rw [circleToSphere_eq, dif_pos h]
  congr 1
  funext _
  show twoThirds.1 0 / twoThirds.1 1 - twoThirds.1 1 / twoThirds.1 0 = 3 / 2
  norm_num [twoThirds]

/-- Degenerate: both endpoints of `Δ¹` are identified in `Δ[1]/∂Δ[1]` and go to `∞`. -/
theorem circleToSphere_vertices :
    circleToSphere (_root_.stdSimplex.vertex 0) = ∞ ∧
      circleToSphere (_root_.stdSimplex.vertex 1) = ∞ := by
  refine ⟨?_, ?_⟩
  · rw [circleToSphere_eq, dif_neg (by simp only [Fin.isValue, Pi.single_eq_same, zero_lt_one,
      ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, lt_self_iff_false, and_false])]
  · rw [circleToSphere_eq, dif_neg (by simp only [Fin.isValue, ne_eq, zero_ne_one,
      not_false_eq_true, Pi.single_eq_of_ne, lt_self_iff_false, Pi.single_eq_same, zero_lt_one,
      and_true])]

/-- `(2/3, 1/3), (1/2, 1/2) ↦ (3/2, 0) ∈ S²`, coordinates in order. -/
theorem sphereComparison_two :
    sphereComparison 1 (Quotient.mk _ ![twoThirds, half]) =
      ((![3 / 2, 0] : Fin 2 → ℝ) : sphere 2) := by
  have h : ∀ i, 0 < (![twoThirds, half] i).1 0 ∧ 0 < (![twoThirds, half] i).1 1 :=
    Fin.forall_fin_two.2 ⟨by norm_num [twoThirds], by norm_num [half]⟩
  rw [sphereComparison_mk, dif_pos h]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · show twoThirds.1 0 / twoThirds.1 1 - twoThirds.1 1 / twoThirds.1 0 = 3 / 2
    norm_num [twoThirds]
  · rw [Fin.fin_one_eq_zero j]
    show half.1 0 / half.1 1 - half.1 1 / half.1 0 = 0
    norm_num [half]

/-- Characterisation: the comparison is `Σₘ₊₁`-equivariant, `Σₘ₊₁` permuting the cube factors
on the left and the coordinates of `Sᵐ⁺¹` on the right. -/
theorem sphereComparison_equivariant (m : ℕ) (τ : Equiv.Perm (Fin (m + 1)))
    (p : Fin (m + 1) → _root_.stdSimplex ℝ (Fin 2)) :
    sphereComparison m (Quotient.mk _ fun i => p (τ.symm i)) =
      sphereAct (m + 1) τ (sphereComparison m (Quotient.mk _ p)) := by
  by_cases hp : ∀ i, 0 < (p i).1 0 ∧ 0 < (p i).1 1
  · rw [sphereComparison_mk, sphereComparison_mk, dif_pos hp, dif_pos fun i => hp (τ.symm i)]
    rfl
  · have hp' : ¬∀ i, 0 < (p (τ.symm i)).1 0 ∧ 0 < (p (τ.symm i)).1 1 :=
      fun h => hp fun i => by simpa only [Equiv.symm_apply_apply] using h (τ i)
    rw [sphereComparison_mk, sphereComparison_mk, dif_neg hp, dif_neg hp']
    rfl

/-- Characterisation: on a `k`-simplex `(f, t)` of `S(Xₙ) ⊗ Δ[1]`, the singular structure map is
`p ↦ σₙ(f p, t(|t|(p)))`, the composite of `Id ∧ ĥ`, `r̂` and `S(σₙ)`. -/
theorem sing_σ_apply (X : _root_.SymmetricSpectrum.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (f : (TopCat.toSSet.obj (TopCat.of (X.X n))).obj k) (t : (Δ[1] : SSet.{0}).obj k)
    (p : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) :
    TopCat.toSSetObjEquiv _ _ (((SymmetricSpectrum.sing X).σ n).app k ⟨f, t⟩) p =
      X.σ n (TopCat.toSSetObjEquiv _ _ f p)
        (circleToSphere (_root_.stdSimplex.map (SSet.stdSimplex.asOrderHom t) p)) :=
  rfl

/-- Characterisation: the singular structure map sends a simplex paired with the degenerate
`k`-simplex at the vertex `0` of `Δ[1]` (a boundary simplex) to the constant simplex at the
basepoint. -/
theorem sing_σ_constVertex (X : _root_.SymmetricSpectrum.{0}) (n k : ℕ)
    (f : C(_root_.stdSimplex ℝ (Fin (k + 1)), X.X n)) (p : _root_.stdSimplex ℝ (Fin (k + 1))) :
    TopCat.toSSetObjEquiv _ _ (((SymmetricSpectrum.sing X).σ n).app (op ⦋k⦌)
      ⟨(TopCat.toSSetObjEquiv (TopCat.of (X.X n)) _).symm f, SSet.stdSimplex.const 1 0 _⟩) p =
        X.base (n + 1) := by
  rw [sing_σ_apply]
  convert X.σ_infty n _
  rw [circleToSphere_eq]
  refine dif_neg fun h => ?_
  have h1 := h.2
  simp only [_root_.stdSimplex.map, Nat.reduceAdd, SSet.stdSimplex.asOrderHom, yoneda_obj_obj,
    Fin.isValue, SSet.stdSimplex.const_down_toOrderHom, OrderHom.const_coe_coe,
    Function.const_zero, FunOnFinite.linearMap_apply_apply, Pi.zero_apply, zero_ne_one,
    Finset.filter_false, Finset.sum_empty, lt_self_iff_false] at h1

/-- Degenerate: the singular spectrum of the point spectrum is levelwise the point (every
simplicial set `S(pt)` has exactly one simplex in each degree). -/
theorem sing_point_subsingleton (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((SymmetricSpectrum.sing pointTop).X n).obj k) :=
  ⟨fun _ _ => (TopCat.toSSetObjEquiv _ k).injective (ContinuousMap.ext fun _ => rfl)⟩

end SSet.SymmetricSpectrum.Sanity

universe u

namespace SSet.SymmetricSpectrum.Sanity.PrepWitness

open Simplicial

/-- A `k`-simplex of `Δ[1]` off `∂Δ[1]` (a surjection `[k] → [1]`), a non-degenerate
coordinate of the simplicial sphere `Sⁿ = (Δ[1]/∂Δ[1])^∧n`. -/
abbrev CubeInterior (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj k) : Prop :=
  t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k

/-- The `k`-simplices of the open cube, tuples in `Δ[1]ₖⁿ` with every coordinate off
`∂Δ[1]`; these are the non-base `k`-simplices of `Sⁿ = Δ[1]ⁿ/∂`. -/
abbrev RCube (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u :=
  {v : Fin n → (Δ[1] : SSet.{u}).obj k // ∀ i, CubeInterior k (v i)}

open Classical in
/-- A tuple as a simplex of `Δ[1]ⁿ/∂`, itself if every coordinate is interior, else the
basepoint `none`. -/
noncomputable def rNorm {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{u}).obj k) : Option (RCube.{u} n k) :=
  if h : ∀ i, CubeInterior k (v i) then Option.some ⟨v, h⟩ else none

/-- An operation on tuples applied to `Δ[1]ⁿ/∂`, the basepoint going to the basepoint. -/
noncomputable def rLift {n n' : ℕ} {k k' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
    (x : Option (RCube.{u} n k)) : Option (RCube.{u} n' k') :=
  x.bind fun v => rNorm (F v.1)

/-- Concatenation `Δ[1]ₖⁿ × Δ[1]ₖᵐ → Δ[1]ₖᵖ` of interior tuples, transported along
`n + m = p`. -/
def rAppend {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ} (v : RCube.{u} n k)
    (w : RCube.{u} m k) : RCube.{u} p k :=
  ⟨fun i => Fin.append v.1 w.1 (Fin.cast h.symm i), fun i =>
    Fin.addCases (motive := fun j => CubeInterior k (Fin.append v.1 w.1 j))
      (fun a => by simpa only [Fin.append_left] using v.2 a)
      (fun b => by simpa only [Fin.append_right] using w.2 b) (Fin.cast h.symm i)⟩

/-- The product `Sⁿ ∧ Sᵐ → Sᵖ` on `k`-simplices, concatenation of interior tuples, the
basepoint absorbing. -/
def rMul {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ} (x : Option (RCube.{u} n k))
    (y : Option (RCube.{u} m k)) : Option (RCube.{u} p k) :=
  x.bind fun v => y.map fun w => rAppend h v w

/-- The simplicial sphere `Sⁿ = (Δ[1]/∂Δ[1])^∧n = Δ[1]ⁿ/∂`, with `k`-simplices the
interior tuples and the basepoint `none`. -/
noncomputable def ringLevel (n : ℕ) : SSet.{u} where
  obj k := Option (RCube.{u} n k)
  map θ := TypeCat.ofHom (rLift fun v i => (Δ[1] : SSet.{u}).map θ (v i))
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_id_apply, TypeCat.ofHom_apply]
    simp only [Functor.map_id_apply]
    have lift_id (x : Option (RCube.{u} n k)) : rLift id x = x := by
      cases x with
      | none => rfl
      | some v => exact (dif_pos v.2 : rNorm v.1 = Option.some ⟨v.1, v.2⟩)
    exact lift_id x
  map_comp f g := by
    have lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
        (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
        (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
        (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
        (x : Option (RCube.{u} n k)) : rLift G (rLift F x) = rLift (G ∘ F) x := by
      cases x with
      | none => rfl
      | some v =>
        by_cases h : ∀ i, CubeInterior k' (F v.1 i)
        · exact congrArg (rLift G) (dif_pos h : rNorm (F v.1) = Option.some ⟨F v.1, h⟩)
        · exact (congrArg (rLift G) (dif_neg h : rNorm (F v.1) = none)).trans
            (dif_neg fun h' => h (hG _ h') : rNorm (G (F v.1)) = none).symm
    have interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
        (t : (Δ[1] : SSet.{u}).obj k) (h : CubeInterior k' ((Δ[1] : SSet.{u}).map θ t)) :
        CubeInterior k t :=
      fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply,
      lift_lift _ _ fun v h i => interior_of_map g _ (h i)]
    simp only [Functor.map_comp_apply]
    rfl

/-- `γ ∈ Σn` acting on `Sⁿ` by permuting coordinates, `v ↦ v ∘ γ⁻¹`. -/
noncomputable def ringLevelPerm (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    ringLevel.{u} n ⟶ ringLevel.{u} n where
  app k := TypeCat.ofHom (rLift fun v i => v (γ.symm i))
  naturality k k' θ := by
    have lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
        (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
        (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
        (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
        (x : Option (RCube.{u} n k)) : rLift G (rLift F x) = rLift (G ∘ F) x := by
      cases x with
      | none => rfl
      | some v =>
        by_cases h : ∀ i, CubeInterior k' (F v.1 i)
        · exact congrArg (rLift G) (dif_pos h : rNorm (F v.1) = Option.some ⟨F v.1, h⟩)
        · exact (congrArg (rLift G) (dif_neg h : rNorm (F v.1) = none)).trans
            (dif_neg fun h' => h (hG _ h') : rNorm (G (F v.1)) = none).symm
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

/-- The `Σn`-action on `Sⁿ` by automorphisms. -/
noncomputable def ringLevelAction (n : ℕ) : Equiv.Perm (Fin n) →* Aut (ringLevel.{u} n) :=
  have lift_id {k : SimplexCategoryᵒᵖ} (x : Option (RCube.{u} n k)) : rLift id x = x := by
    cases x with
    | none => rfl
    | some v => exact (dif_pos v.2 : rNorm v.1 = Option.some ⟨v.1, v.2⟩)
  have lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
      (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
      (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
      (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
      (x : Option (RCube.{u} n k)) : rLift G (rLift F x) = rLift (G ∘ F) x := by
    cases x with
    | none => rfl
    | some v =>
      by_cases h : ∀ i, CubeInterior k' (F v.1 i)
      · exact congrArg (rLift G) (dif_pos h : rNorm (F v.1) = Option.some ⟨F v.1, h⟩)
      · exact (congrArg (rLift G) (dif_neg h : rNorm (F v.1) = none)).trans
          (dif_neg fun h' => h (hG _ h') : rNorm (G (F v.1)) = none).symm
  have interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
      (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ j, CubeInterior k (v (γ.symm j)))
      (i : Fin n) : CubeInterior k (v i) := by
    simpa only [Equiv.symm_apply_apply] using h (γ i)
  have hc (γ δ : Equiv.Perm (Fin n)) :
      ringLevelPerm n δ ≫ ringLevelPerm n γ = ringLevelPerm n (γ * δ) := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact lift_lift (fun v i => v (δ.symm i)) (fun v i => v (γ.symm i)) (interior_of_perm γ) x
  have h1 : ringLevelPerm.{u} n 1 = 𝟙 _ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact lift_id x
  { toFun γ := { hom := ringLevelPerm n γ, inv := ringLevelPerm n γ⁻¹
                 hom_inv_id := by rw [hc, inv_mul_cancel, h1]
                 inv_hom_id := by rw [hc, mul_inv_cancel, h1] }
    map_one' := Iso.ext h1
    map_mul' γ δ := Iso.ext (hc γ δ).symm }

/-- `μₙ,ₘ : Sⁿ ∧ Sᵐ → Sᵖ` for `n + m = p`, concatenation of coordinates, first factor
first. -/
noncomputable def ringLevelμ (n m p : ℕ) (h : n + m = p) :
    ringLevel.{u} n ⊗ ringLevel.{u} m ⟶ ringLevel.{u} p where
  app k := TypeCat.ofHom fun xy => rMul h xy.1 xy.2
  naturality k k' θ := by
    have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
        rNorm v = Option.some ⟨v, h⟩ :=
      dif_pos h
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        rNorm v = none :=
      dif_neg h
    have interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k)
        (h : ∀ j, CubeInterior k (Fin.append v w j)) (i : Fin n) : CubeInterior k (v i) := by
      simpa only [Fin.append_left] using h (Fin.castAdd m i)
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (RCube.{u} n k)) : rMul h x (none : Option (RCube.{u} m k)) = none := by
      cases x <;> rfl
    have normalize_append {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k) :
        rNorm (fun i => Fin.append v w (Fin.cast h.symm i)) =
          rMul h (rNorm v) (rNorm w) := by
      subst h
      by_cases hv : ∀ i, CubeInterior k (v i)
      · by_cases hw : ∀ i, CubeInterior k (w i)
        · rw [normalize_of_interior v hv, normalize_of_interior w hw]
          exact normalize_of_interior _ _
        · rw [normalize_of_not_interior w hw]
          refine (normalize_of_not_interior _ fun h => hw fun i => ?_).trans ?_
          · simpa only [Fin.cast_eq_self, Fin.append_right] using h (Fin.natAdd n i)
          · cases rNorm v <;> rfl
      · rw [normalize_of_not_interior v hv]
        exact normalize_of_not_interior _ fun h => hv (interior_of_append v w fun j => h j)
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_
    have key : rMul h (rLift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) x)
        (rLift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) y) =
          rLift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (rMul h x y) := by
      subst h
      cases x with
      | none => rfl
      | some v =>
        cases y with
        | none => exact mul_none _ _
        | some w =>
          refine Eq.trans (normalize_append rfl (fun i => (Δ[1] : SSet.{u}).map θ (v.1 i))
            (fun i => (Δ[1] : SSet.{u}).map θ (w.1 i))).symm ?_
          refine congrArg rNorm (funext fun i => ?_)
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · exact (Fin.append_left _ _ a).trans (congrArg _ (Fin.append_left v.1 w.1 a)).symm
          · exact (Fin.append_right _ _ b).trans (congrArg _ (Fin.append_right v.1 w.1 b)).symm
    exact key

/-- The unit `ι₀ : S⁰ → S₀`, the non-base vertex (the empty tuple) of `Δ[1]⁰/∂`. -/
noncomputable def ringLevelι₀ : 𝟙_ SSet.{u} ⟶ ringLevel.{u} 0 where
  app _ := TypeCat.ofHom fun _ => Option.some ⟨Fin.elim0, fun i => i.elim0⟩
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun _ => ?_
    have key : (Option.some ⟨Fin.elim0, fun i => i.elim0⟩ : Option (RCube.{u} 0 k')) =
        rLift (fun v i => (Δ[1] : SSet.{u}).map θ (v i))
          (Option.some ⟨Fin.elim0, fun i => i.elim0⟩) :=
      have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
          (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
          rNorm v = Option.some ⟨v, h⟩ :=
        dif_pos h
      (congrArg Option.some (Subtype.ext (funext fun i => i.elim0))).trans
        (normalize_of_interior _ fun i => i.elim0).symm
    exact key

/-- The unit `ι₁ : S¹ = Δ[1]/∂Δ[1] → S₁`, the quotient map `t ↦ [t]`. -/
noncomputable def ringLevelι₁ : Δ[1] ⟶ ringLevel.{u} 1 where
  app _ := TypeCat.ofHom fun t => rNorm fun _ => t
  naturality k k' θ := by
    have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
        rNorm v = Option.some ⟨v, h⟩ :=
      dif_pos h
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        rNorm v = none :=
      dif_neg h
    have lift_normalize {n n' : ℕ} {k k' : SimplexCategoryᵒᵖ}
        (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
        (hF : ∀ v, (∀ j, CubeInterior k' (F v j)) → ∀ i, CubeInterior k (v i))
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) : rLift F (rNorm v) = rNorm (F v) := by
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
    have key : rNorm (fun _ : Fin 1 => (Δ[1] : SSet.{u}).map θ t) =
        rLift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (rNorm fun _ => t) :=
      (lift_normalize _ (fun v h i => interior_of_map θ _ (h i)) _).symm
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

end SSet.SymmetricSpectrum.Sanity.PrepWitness

namespace SSet.SymmetricSpectrum.Sanity

open Simplicial PrepWitness

/-- The simplicial symmetric sphere ring spectrum `S`: `Sₙ = Δ[1]ⁿ/∂` with `Σn` permuting
coordinates, multiplication `Sⁿ ∧ Sᵐ → Sⁿ⁺ᵐ` the concatenation of coordinates (first factor
first) transported to `k = n + m`, unit `ι₀` the non-base vertex of `S⁰` and
`ι₁ : Δ[1] → Δ[1]/∂Δ[1]` the quotient map.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
See more: Schwede, Symmetric spectra, Example 1.8.
Catalogue: ht-def-symmetric-ring-spectrum-3. -/
noncomputable def sRing_prepWitness : SSet.SymmetricRingSpectrum.{u} where
  R := ringLevel
  base _ := { app _ := TypeCat.ofHom fun _ => none }
  act := ringLevelAction
  act_base _ _ := rfl
  μ := ringLevelμ
  μ_base_left _ _ _ _ := rfl
  μ_base_right n m p h := by
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (RCube.{u} n k)) : rMul h x (none : Option (RCube.{u} m k)) = none := by
      cases x <;> rfl
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ => ?_)
    exact mul_none h x
  μ_equivariant n m p h γ τ := by
    have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
        rNorm v = Option.some ⟨v, h⟩ :=
      dif_pos h
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        rNorm v = none :=
      dif_neg h
    have interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k)
        (h : ∀ j, CubeInterior k (Fin.append v w j)) (i : Fin n) : CubeInterior k (v i) := by
      simpa only [Fin.append_left] using h (Fin.castAdd m i)
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (RCube.{u} n k)) : rMul h x (none : Option (RCube.{u} m k)) = none := by
      cases x <;> rfl
    have normalize_append {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k) :
        rNorm (fun i => Fin.append v w (Fin.cast h.symm i)) =
          rMul h (rNorm v) (rNorm w) := by
      subst h
      by_cases hv : ∀ i, CubeInterior k (v i)
      · by_cases hw : ∀ i, CubeInterior k (w i)
        · rw [normalize_of_interior v hv, normalize_of_interior w hw]
          exact normalize_of_interior _ _
        · rw [normalize_of_not_interior w hw]
          refine (normalize_of_not_interior _ fun h => hw fun i => ?_).trans ?_
          · simpa only [Fin.cast_eq_self, Fin.append_right] using h (Fin.natAdd n i)
          · cases rNorm v <;> rfl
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
    have key : rMul rfl (rLift (fun v i => v (γ.symm i)) x) (rLift (fun v i => v (τ.symm i)) y) =
        rLift (fun v i => v (((finCongr rfl).permCongr (Equiv.Perm.blockSum n m (γ, τ))).symm i))
          (rMul (rfl : n + m = n + m) x y) := by
      cases x with
      | none => rfl
      | some v =>
        cases y with
        | none => exact mul_none _ _
        | some w =>
          refine (normalize_append rfl _ _).symm.trans (congrArg rNorm (funext fun i => ?_))
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v.1 w.1) (hL a)).trans
              (Fin.append_left v.1 w.1 _)).symm
          · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v.1 w.1) (hR b)).trans
              (Fin.append_right v.1 w.1 _)).symm
    exact key
  ι₀ := ringLevelι₀
  ι₁ := ringLevelι₁
  ι₁_boundary := by
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        rNorm v = none :=
      dif_neg h
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun t => ?_)
    exact normalize_of_not_interior _ fun h => h 0 t.2
  μ_assoc n m p := by
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (RCube.{u} n k)) : rMul h x (none : Option (RCube.{u} m k)) = none := by
      cases x <;> rfl
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, z⟩ => ?_)
    have key : rMul rfl (rMul rfl x y) z = rMul (Nat.add_assoc n m p).symm x (rMul rfl y z) := by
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
    have key : rMul (Nat.zero_add n) (Option.some ⟨Fin.elim0, fun i => i.elim0⟩) x = x := by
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
    have key : rMul rfl x (Option.some ⟨Fin.elim0, fun i => i.elim0⟩) = x := by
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
        rNorm v = Option.some ⟨v, h⟩ :=
      dif_pos h
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        rNorm v = none :=
      dif_neg h
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (RCube.{u} n k)) : rMul h x (none : Option (RCube.{u} m k)) = none := by
      cases x <;> rfl
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    have key : rLift (fun v i => v ((Equiv.Perm.blockShuffle n 1).symm i))
        (rMul rfl x (rNorm fun _ => t)) = rMul (Nat.add_comm 1 n) (rNorm fun _ => t) x := by
      cases x with
      | none => exact (mul_none _ _).symm
      | some v =>
        by_cases ht : CubeInterior k t
        · rw [normalize_of_interior (fun _ : Fin 1 => t) fun _ => ht]
          refine Eq.trans ?_ (normalize_of_interior _ (rAppend (Nat.add_comm 1 n)
            ⟨fun _ => t, fun _ => ht⟩ v).2)
          refine congrArg rNorm (funext fun i => ?_)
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

/-- Non-degeneracy: the unit `ι₀` of the sphere ring spectrum is not the basepoint of `S⁰`.
Catalogue: ht-def-symmetric-ring-spectrum-3. -/
theorem sRing_prepWitness_unit_ne_base :
    sRing_prepWitness.{0}.ι₀ ≠ sRing_prepWitness.{0}.base 0 := fun h => by
  have := congrArg (fun φ => φ.app (op (SimplexCategory.mk 0)) PUnit.unit) h
  exact Option.some_ne_none _ this

/-- The unit morphism of symmetric spectra of simplicial sets from the simplicial sphere spectrum
`S` (`Sₙ = Δ[1]ⁿ/∂`) to the Boolean spectrum `B`: at level `0` the isomorphism
`S⁰ ≅ {false, true}` (non-base vertex to `true`), at levels `≥ 1` the basepoint. It preserves
basepoints, is `Σn`-equivariant and commutes with the structure maps; it is not the zero map.
See more: Schwede, Symmetric spectra, Definition 3.1 (morphisms of `Sp_sS`).
Catalogue: ht-def-symmetric-spectrum-of-simplicial-sets. -/
noncomputable def sphereUnitToBool_prepWitness :
    SSet.SymmetricSpectrum.Hom sphereSpectrum boolSpectrum where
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
vertex of `S⁰` to the non-base vertex `true` of `B₀`.
Catalogue: ht-def-symmetric-spectrum-of-simplicial-sets. -/
theorem sphereUnitToBool_prepWitness_app_zero :
    (sphereUnitToBool_prepWitness.app 0).app (op (SimplexCategory.mk 0))
      (Option.some ⟨Fin.elim0, fun i => i.elim0⟩) = true :=
  rfl

end SSet.SymmetricSpectrum.Sanity

