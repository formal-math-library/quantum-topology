import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

open CategoryTheory MonoidalCategory OnePoint

universe u v

namespace SymmetricRingSpectrum.Sanity

/-- Degenerate case: the unit `ι₀ : S⁰ → S₀` of the sphere spectrum hits the non-base point, so
`S` is not the trivial ring spectrum. -/
theorem sphere_unit_ne_base :
    sphereSpectrum.ι₀ ((0 : Fin 0 → ℝ) : sphere 0) ≠ sphereSpectrum.base 0 :=
  OnePoint.coe_ne_infty _

/-- Characterisation: the multiplication `Sⁿ ∧ Sᵐ → Sⁿ⁺ᵐ` of the sphere spectrum concatenates
coordinates, first factor first. -/
theorem sphere_μ_coe (n m : ℕ) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    sphereSpectrum.μ n m (n + m) rfl (a : sphere n) (b : sphere m) =
      ((Fin.append a b : Fin (n + m) → ℝ) : sphere (n + m)) :=
  rfl

/-- Characterisation: in degree `(0, 0)` the opposite multiplication is the reversed product,
`μ^op₀,₀(x, y) = μ₀,₀(y, x)` (`χ₀,₀` is the identity of `Σ₀`). -/
theorem op_μ_zero (R : SymmetricRingSpectrum.{u}) (x y : R.R 0) :
    R.op.μ 0 0 0 rfl x y = R.μ 0 0 0 rfl y x := by
  show R.act 0 _ (R.μ 0 0 0 _ y x) = _
  rw [Subsingleton.elim (Equiv.Perm.blockShuffleTo 0 0 0 (Nat.add_comm 0 0)) 1, map_one,
    Homeomorph.one_apply]

/-- The multiplication of the sphere spectrum on finite points, for any `n + m = k`. -/
theorem sphere_μ_coe_of_eq (n m k : ℕ) (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    sphereSpectrum.μ n m k h (a : sphere n) (b : sphere m) =
      ((fun i => Fin.append a b (Fin.cast h.symm i) : Fin k → ℝ) : sphere k) := by
  subst h
  rfl

/-- Characterisation (commutativity of `S`): the opposite multiplication of the sphere spectrum
is its multiplication, `μ^op_{n,m} = μ_{n,m}` at every level. -/
theorem sphere_op_μ (n m k : ℕ) (h : n + m = k) (x : sphere n) (y : sphere m) :
    sphereSpectrum.op.μ n m k h x y = sphereSpectrum.μ n m k h x y := by
  subst h
  induction x using OnePoint.rec with
  | infty =>
    exact (sphereSpectrum.op.μ_base_left n m _ rfl y).trans
      (sphereSpectrum.μ_base_left n m _ rfl y).symm
  | coe a =>
    induction y using OnePoint.rec with
    | infty =>
      exact (sphereSpectrum.op.μ_base_right n m _ rfl _).trans
        (sphereSpectrum.μ_base_right n m _ rfl _).symm
    | coe b =>
      change sphereAct (n + m) (Equiv.Perm.blockShuffleTo m n (n + m) _)
        (sphereSpectrum.μ m n (n + m) _ (b : sphere m) (a : sphere n)) = _
      rw [sphere_μ_coe_of_eq, sphere_μ_coe_of_eq]
      refine congrArg OnePoint.some (funext fun i => ?_)
      change Fin.append b a (Fin.cast _ ((Equiv.Perm.blockShuffleTo m n (n + m) _).symm i)) =
        Fin.append a b (Fin.cast rfl i)
      obtain ⟨j, rfl⟩ := (Equiv.Perm.blockShuffleTo m n (n + m)
        ((Nat.add_comm m n).trans rfl)).surjective i
      rw [Equiv.symm_apply_apply]
      obtain ⟨j, rfl⟩ := (finCongr ((Nat.add_comm m n).trans rfl)).surjective j
      refine Fin.addCases (fun c => ?_) (fun d => ?_) j
      · refine (Fin.append_left b a c).trans (Eq.trans (Fin.append_right a b c).symm
          (congrArg (Fin.append a b) (Fin.ext ?_)))
        simp only [Fin.val_natAdd, Equiv.Perm.blockShuffleTo, Equiv.Perm.blockShuffle,
          finCongr_apply, Equiv.permCongr_apply, finCongr_symm, Fin.cast_cast, Fin.cast_eq_self,
          Equiv.trans_apply, finAddFlip_apply_castAdd, Fin.cast_natAdd, Fin.cast_addNat]
      · refine (Fin.append_right b a d).trans (Eq.trans (Fin.append_left a b d).symm
          (congrArg (Fin.append a b) (Fin.ext ?_)))
        simp only [Fin.val_castAdd, Equiv.Perm.blockShuffleTo, Equiv.Perm.blockShuffle,
          finCongr_apply, Fin.cast_natAdd, Equiv.permCongr_apply, finCongr_symm, Fin.cast_addNat,
          Equiv.trans_apply, finAddFlip_apply_natAdd, Fin.cast_cast, Fin.cast_eq_self]

/-- Characterisation: the structure map `σₙ = μₙ,₁(-, ι₁ -) : Sⁿ ∧ S¹ → Sⁿ⁺¹` of the sphere
spectrum is the canonical homeomorphism, appending the circle coordinate. -/
theorem sphere_σ_coe (n : ℕ) (a : Fin n → ℝ) (c : Fin 1 → ℝ) :
    sphereSpectrum.μ n 1 (n + 1) rfl (a : sphere n) (sphereSpectrum.ι₁ (c : sphere 1)) =
      ((Fin.append a c : Fin (n + 1) → ℝ) : sphere (n + 1)) :=
  rfl

/-- Characterisation: `R^op^op` has the multiplication of `R` (`χ_{n,m} χ_{m,n} = 1`). -/
theorem op_op_μ (R : SymmetricRingSpectrum.{u}) (n m k : ℕ) (h : n + m = k) (x : R.R n)
    (y : R.R m) : R.op.op.μ n m k h x y = R.μ n m k h x y := by
  change R.act k _ (R.act k _ (R.μ n m k _ x y)) = _
  rw [← Homeomorph.mul_apply, ← map_mul]
  convert congrArg (fun P => R.act k P (R.μ n m k h x y)) (show Equiv.Perm.blockShuffleTo m n k
    ((Nat.add_comm m n).trans h) * Equiv.Perm.blockShuffleTo n m k
      ((Nat.add_comm n m).trans ((Nat.add_comm m n).trans h)) = 1 from
    Equiv.ext fun i => by
      simp only [Equiv.Perm.blockShuffleTo, Equiv.Perm.blockShuffle, finAddFlip,
        Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, finCongr_symm,
        finCongr_apply, Equiv.trans_apply, Equiv.sumComm_apply, Fin.cast_cast, Fin.cast_eq_self,
        Equiv.symm_apply_apply, Sum.swap_swap, Equiv.apply_symm_apply, Equiv.Perm.coe_one, id_eq])
  rw [map_one, Homeomorph.one_apply]

end SymmetricRingSpectrum.Sanity

namespace CategoryTheory.EnrichedCategory.Sanity

/-- Agreement: for an ordinary category viewed as `Type`-enriched, the product of `End(X)` is
Mathlib's `End X` product `f * g = f ∘ g` (`= g ≫ f`). -/
theorem endMon_mul_type {C : Type u} [Category.{v} C] (X : C) (f g : End X) :
    letI := enrichedCategoryTypeOfCategory C
    (MonObj.mul : (endMon (Type v) X).X ⊗ (endMon (Type v) X).X ⟶ (endMon (Type v) X).X)
      ((f, g) : (X ⟶ X) × (X ⟶ X)) = f * g :=
  rfl

/-- Agreement: the unit of `End(X)` is the identity of `X`. -/
theorem endMon_one_type {C : Type u} [Category.{v} C] (X : C) :
    letI := enrichedCategoryTypeOfCategory C
    (MonObj.one : 𝟙_ (Type v) ⟶ (endMon (Type v) X).X) PUnit.unit = (𝟙 X : X ⟶ X) :=
  rfl

open MonoidalClosed in
/-- Test (`End_Sp(S) ≃ S` in the module's generality): for `V` braided and closed monoidal,
enriched over itself, the endomorphism monoid of the unit object is the trivial monoid. -/
theorem endMon_unit_iso (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
    [MonoidalClosed V] : Nonempty (endMon V (𝟙_ V) ≅ Mon.trivial V) := by
  have hη : IsIso (eId V (𝟙_ V)) := by
    refine ⟨(λ_ ((ihom (𝟙_ V)).obj (𝟙_ V))).inv ≫ (ihom.ev (𝟙_ V)).app (𝟙_ V), ?_, ?_⟩
    · change curry (ρ_ (𝟙_ V)).hom ≫ _ = _
      rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
        whiskerLeft_curry_ihom_ev_app, ← unitors_equal, Iso.inv_hom_id]
    · change _ ≫ curry (ρ_ (𝟙_ V)).hom = 𝟙 _
      refine uncurry_injective ?_
      rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev, ← unitors_equal,
        leftUnitor_naturality, Iso.hom_inv_id_assoc]
  have : IsIso ((Mon.forget V).map (default : Mon.trivial V ⟶ endMon V (𝟙_ V))) := hη
  have : IsIso (default : Mon.trivial V ⟶ endMon V (𝟙_ V)) :=
    isIso_of_reflects_iso _ (Mon.forget V)
  exact ⟨(asIso (default : Mon.trivial V ⟶ endMon V (𝟙_ V))).symm⟩

end CategoryTheory.EnrichedCategory.Sanity

namespace ReducedLinearization.Sanity

/-- Degenerate case: the linearization of a one-point space is the zero group. -/
theorem eq_zero_of_unique (A : Type u) [AddCommGroup A] (K : Type v) [Unique K]
    (x : ReducedLinearization A K default) : x = 0 := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact (QuotientAddGroup.eq_zero_iff f).2 ⟨f default, (Finsupp.unique_single f).symm⟩

/-- Agreement: `A[S⁰] ≅ A`; `a ↦ a · x` is a bijection for the non-base point of
`S⁰ = {false, true}` based at `false`. -/
theorem of_true_bijective (A : Type u) [AddCommGroup A] :
    Function.Bijective (fun a : A => of A Bool false a true) := by
  refine ⟨fun a a' h => ?_, fun x => ?_⟩
  · obtain ⟨c, hc⟩ := (QuotientAddGroup.eq).1 h
    exact neg_add_eq_zero.1 (by
      simpa only [Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply,
        Finsupp.single_eq_same, Finsupp.singleAddHom_apply, ne_eq, Bool.true_eq_false,
        not_false_eq_true, Finsupp.single_eq_of_ne] using
        (congrArg (fun f : Bool →₀ A => f true) hc).symm)
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨f true, (QuotientAddGroup.eq).2 ⟨f false, ?_⟩⟩
    ext b
    cases b <;> simp only [Finsupp.singleAddHom_apply, Finsupp.single_eq_same, Finsupp.coe_add,
      Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, ne_eq, Bool.false_eq_true, Bool.true_eq_false,
      not_false_eq_true, Finsupp.single_eq_of_ne, neg_zero, zero_add, neg_add_cancel]

/-- Characterisation (final topology): a map out of `A[K]` is continuous iff all its composites
with `Kⁿ → A[K]`, `x ↦ Σ aᵢ · xᵢ`, are continuous. -/
theorem continuous_iff {A : Type u} [AddCommGroup A] {K : Type v} [TopologicalSpace K] {k₀ : K}
    {Y : Type*} [TopologicalSpace Y] (g : ReducedLinearization A K k₀ → Y) :
    Continuous g ↔ ∀ (n : ℕ) (a : Fin n → A),
      Continuous fun x : Fin n → K => g (∑ i, of A K k₀ (a i) (x i)) := by
  change @Continuous _ _ (⨆ (n : ℕ) (a : Fin n → A), TopologicalSpace.coinduced
    (fun x : Fin n → K => ∑ i, of A K k₀ (a i) (x i)) inferInstance) _ g ↔ _
  simp only [continuous_iSup_dom, continuous_coinduced_dom]
  rfl

/-- Characterisation: each `Kⁿ → A[K]`, `x ↦ Σ aᵢ · xᵢ`, is continuous. -/
theorem continuous_sum {A : Type u} [AddCommGroup A] {K : Type v} [TopologicalSpace K] {k₀ : K}
    (n : ℕ) (a : Fin n → A) : Continuous fun x : Fin n → K => ∑ i, of A K k₀ (a i) (x i) :=
  (continuous_iff id).1 continuous_id n a

/-- Characterisation: `K → A[K]`, `x ↦ a · x`, is continuous. -/
theorem of_continuous {A : Type u} [AddCommGroup A] {K : Type v} [TopologicalSpace K] {k₀ : K}
    (a : A) : Continuous (of A K k₀ a) := by
  refine ((continuous_sum (k₀ := k₀) 1 ![a]).comp
    (continuous_pi fun _ => continuous_id)).congr fun x => ?_
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_fin_one,
    Finset.sum_singleton, id_eq, Function.comp_apply]

/-- Characterisation (functoriality): `A[f]` sends `a · x` to `a · f(x)`. -/
theorem map_of {A : Type u} [AddCommGroup A] {K : Type v} {L : Type*} [TopologicalSpace K]
    [TopologicalSpace L] {k₀ : K} {l₀ : L} (f : C(K, L)) (hf : f k₀ = l₀) (a : A) (x : K) :
    map A K k₀ f hf (of A K k₀ a x) = of A L l₀ a (f x) := by
  change QuotientAddGroup.mk (Finsupp.mapDomain f (Finsupp.single x a)) = _
  rw [Finsupp.mapDomain_single]
  rfl

/-- Characterisation (functoriality): `A[f] : A[K] → A[L]` is continuous. -/
theorem map_continuous {A : Type u} [AddCommGroup A] {K : Type v} {L : Type*}
    [TopologicalSpace K] [TopologicalSpace L] {k₀ : K} {l₀ : L} (f : C(K, L))
    (hf : f k₀ = l₀) : Continuous (map A K k₀ f hf) := by
  refine (continuous_iff _).2 fun n a => ?_
  refine ((continuous_sum (k₀ := l₀) n a).comp (continuous_pi fun i => f.continuous.comp
    (continuous_apply i))).congr fun x => ?_
  simp only [Function.comp_apply, map_sum, map_of]

end ReducedLinearization.Sanity

namespace SSet.SymmetricSpectrum.Sanity

open CartesianMonoidalCategory Simplicial

/-- The point spectrum, every level the terminal simplicial set. -/
def suspension_pointSpectrum : SSet.SymmetricSpectrum.{0} where
  X _ := 𝟙_ SSet
  base _ := 𝟙 _
  act _ := 1
  act_base _ _ := toUnit_unique _ _
  σ _ := toUnit _
  σ_base _ := toUnit_unique _ _
  σ_boundary _ := toUnit_unique _ _
  equivariant _ _ _ _ _ _ _ := rfl

/-- Characterisation (structure map): `σₙ : (K ∧ Sⁿ) ∧ S¹ → K ∧ Sⁿ⁺¹` of `Σ^∞K` appends the circle
coordinate, `((x, v), t) ↦ (x, v, t)`. -/
theorem suspensionSpectrum_σ (K : SSet.{u}) (k₀ : 𝟙_ SSet.{u} ⟶ K) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) (x : K.obj k) (v : Fin n → Δ[1].obj k) (t : Δ[1].obj k) :
    ((suspensionSpectrum K k₀).σ n).app k
      (@Prod.mk ((smashCube K k₀ n).obj k) (Δ[1].obj k) (Quotient.mk _ (x, v)) t) =
      Quotient.mk _ (x, Fin.snoc (α := fun _ => _) v t) :=
  rfl

/-- Non-degeneracy: a simplex `(x, v)` of `K ∧ Sⁿ` with `x` off the basepoint and no coordinate
in `∂Δ[1]` is not the basepoint of `Σ^∞K`. -/
theorem suspensionSpectrum_mk_ne_base (K : SSet.{u}) (k₀ : 𝟙_ SSet.{u} ⟶ K) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) (x : K.obj k) (v : Fin n → Δ[1].obj k)
    (hx : x ≠ k₀.app k PUnit.unit) (hv : ∀ i, v i ∉ (∂Δ[1]).obj k) :
    (Quotient.mk _ (x, v) : ((suspensionSpectrum K k₀).X n).obj k) ≠
      ((suspensionSpectrum K k₀).base n).app k PUnit.unit := by
  intro h
  rcases Quotient.exact h with h | ⟨h | ⟨i, hi⟩, -⟩
  · exact hx (congrArg Prod.fst h)
  · exact hx h
  · exact hv i hi

/-- Degenerate case: `Σ^∞(point) = 0`, every simplex of every level is the basepoint. -/
theorem suspensionSpectrum_point (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : ((suspensionSpectrum (𝟙_ SSet.{u}) (𝟙 _)).X n).obj k) :
    x = ((suspensionSpectrum (𝟙_ SSet.{u}) (𝟙 _)).base n).app k PUnit.unit := by
  induction x using Quotient.ind
  exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)

/-- Characterisation: the structure map of `S¹ ∧ X` applies `σₙ` of `X` and leaves the suspension
coordinate alone, `((x, s), t) ↦ (σₙ(x, t), s)`. -/
theorem suspension_σ (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (X.X n).obj k) (s : Fin 1 → Δ[1].obj k) (t : Δ[1].obj k) :
    ((suspension X).σ n).app k
      (@Prod.mk ((smashCube (X.X n) (X.base n) 1).obj k) (Δ[1].obj k) (Quotient.mk _ (x, s)) t) =
      Quotient.mk _ ((X.σ n).app k (@Prod.mk ((X.X n).obj k) (Δ[1].obj k) x t), s) :=
  rfl

/-- Characterisation: `Σn` acts on `S¹ ∧ Xₙ` through `Xₙ`, leaving the suspension coordinate
alone. -/
theorem suspension_act (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ : Equiv.Perm (Fin n))
    (k : SimplexCategoryᵒᵖ) (x : (X.X n).obj k) (s : Fin 1 → Δ[1].obj k) :
    ((suspension X).act n γ).hom.app k (Quotient.mk _ (x, s)) =
      Quotient.mk _ ((X.act n γ).hom.app k x, s) :=
  rfl

/-- Degenerate case: the suspension of the point spectrum is the point spectrum levelwise. -/
theorem suspension_point (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : ((suspension suspension_pointSpectrum).X n).obj k) :
    x = ((suspension suspension_pointSpectrum).base n).app k PUnit.unit := by
  induction x using Quotient.ind
  exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)

/-- Characterisation: the structure map of `ΩX` sends a loop `ω` and `t ∈ Δ[1]ₖ` to
`(p, s) ↦ σₙ(ω(p, s), t(p))`, leaving the loop coordinate `s` alone. -/
theorem loop_σ (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (ω : (loopLevel (X.X n) (X.base n)).obj k) (t : Δ[1].obj k) :
    (((loop X).σ n).app k
      (@Prod.mk ((loopLevel (X.X n) (X.base n)).obj k) (Δ[1].obj k) ω t)).1 =
      lift ω.1 (fst _ _ ≫ yonedaEquiv.symm t) ≫ X.σ n :=
  rfl

/-- Degenerate case: the loop spectrum of the point spectrum is the point spectrum levelwise. -/
theorem loop_point (n : ℕ) (k : SimplexCategoryᵒᵖ) (ω : ((loop suspension_pointSpectrum).X n).obj k) :
    ω = ((loop suspension_pointSpectrum).base n).app k PUnit.unit :=
  Subtype.ext (toUnit_unique _ _)

end SSet.SymmetricSpectrum.Sanity

namespace SSet.SymmetricSpectrum.Sanity

open CartesianMonoidalCategory Simplicial Opposite SSet.OpenCube

/-- An interior tuple normalizes to itself. -/
theorem normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
    normalize v = Option.some ⟨v, h⟩ :=
  dif_pos h

/-- A tuple with a coordinate in `∂Δ[1]` normalizes to the basepoint. -/
theorem normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
    normalize v = none :=
  dif_neg h

/-- Lifting an operation that reflects interiority commutes with normalizing. -/
theorem lift_normalize {n n' : ℕ} {k k' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
    (hF : ∀ v, (∀ j, CubeInterior k' (F v j)) → ∀ i, CubeInterior k (v i))
    (v : Fin n → (Δ[1] : SSet.{u}).obj k) : lift F (normalize v) = normalize (F v) := by
  by_cases h : ∀ i, CubeInterior k (v i)
  · rw [normalize_of_interior v h]
    rfl
  · rw [normalize_of_not_interior v h, normalize_of_not_interior _ fun h' => h (hF v h')]
    rfl

/-- `∂Δ[1]` is a subcomplex, so simplicial operators reflect interiority. -/
theorem suspension_interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : (Δ[1] : SSet.{u}).obj k)
    (h : CubeInterior k' ((Δ[1] : SSet.{u}).map θ t)) : CubeInterior k t :=
  fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht)

/-- Permuting coordinates reflects interiority. -/
theorem suspension_interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ j, CubeInterior k (v (γ.symm j))) (i : Fin n) :
    CubeInterior k (v i) := by
  simpa only [Equiv.symm_apply_apply] using h (γ i)

/-- Appending a coordinate reflects interiority. -/
theorem suspension_interior_of_snoc {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{u}).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) (h : ∀ j, CubeInterior k (Fin.snoc (α := fun _ => _) v t j))
    (i : Fin n) : CubeInterior k (v i) := by
  simpa only [Fin.snoc_castSucc] using h i.castSucc

/-- Normalizing a concatenation is the product of the normalized blocks. -/
theorem normalize_append {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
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
    exact normalize_of_not_interior _ fun h => hv fun i => by
      simpa only [Fin.cast_eq_self, Fin.append_left] using h (Fin.castAdd m i)

/-- `S⁰`, the constant simplicial set on `Bool`. -/
def sphereZero : SSet.{0} := (Functor.const _).obj Bool

/-- The basepoint `false` of `S⁰`. -/
def sphereZeroBase : 𝟙_ SSet.{0} ⟶ sphereZero where
  app _ := TypeCat.ofHom fun _ => false

/-- `S⁰ ∧ Sⁿ → Sⁿ`, `(true, v) ↦ [v]` and `(false, v) ↦ *`. -/
noncomputable def toSphereApp (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (smashCube sphereZero sphereZeroBase n).obj k → (sphereLevel.{0} n).obj k :=
  Quotient.lift (fun p => cond p.1 (normalize p.2) none) (by
    have hb : ∀ p ∈ smashCubeBad sphereZero sphereZeroBase n k,
        cond p.1 (normalize p.2) none = none := by
      rintro ⟨b, v⟩ (hb | ⟨i, hi⟩)
      · change b = false at hb
        subst hb
        rfl
      · cases b
        · rfl
        · exact normalize_of_not_interior v fun h => h i hi
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · exact (hb p hp).trans (hb q hq).symm)

/-- `Sⁿ → S⁰ ∧ Sⁿ`, `[v] ↦ (true, v)` and `* ↦ *`. -/
def ofSphereApp (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (sphereLevel.{0} n).obj k → (smashCube sphereZero sphereZeroBase n).obj k :=
  fun x => x.elim ((smashCubeBase sphereZero sphereZeroBase n).app k PUnit.unit)
    fun v => Quotient.mk _ (true, v.1)

/-- `ofSphereApp` of a normalized tuple is the class of `(true, v)`. -/
theorem ofSphereApp_normalize (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) :
    ofSphereApp n k (normalize v) = Quotient.mk _ (true, v) := by
  by_cases h : ∀ i, CubeInterior k (v i)
  · rw [normalize_of_interior v h]
    rfl
  · rw [normalize_of_not_interior v h]
    exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inr (not_forall_not.1 h)⟩)

/-- The levelwise map `Σ^∞S⁰ → S`. -/
noncomputable def toSphere : suspensionSpectrum sphereZero sphereZeroBase ⟶ sphereSpectrum where
  app n :=
    { app k := TypeCat.ofHom (toSphereApp n k)
      naturality k k' θ := by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        induction x using Quotient.ind with | _ p => ?_
        obtain ⟨b, v⟩ := p
        have key : toSphereApp n k'
            (Quotient.mk _ (b, fun i => (Δ[1] : SSet.{0}).map θ (v i))) =
              lift (fun v i => (Δ[1] : SSet.{0}).map θ (v i))
                (toSphereApp n k (Quotient.mk _ (b, v))) := by
          cases b
          · rfl
          · exact (lift_normalize _ (fun v h i => suspension_interior_of_map θ _ (h i)) v).symm
        exact key }
  base _ := rfl
  act n γ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    induction x using Quotient.ind with | _ p => ?_
    obtain ⟨b, v⟩ := p
    have key : toSphereApp n k (Quotient.mk _ (b, fun i => v (γ.symm i))) =
        lift (fun v i => v (γ.symm i)) (toSphereApp n k (Quotient.mk _ (b, v))) := by
      cases b
      · rfl
      · exact (lift_normalize _ (suspension_interior_of_perm γ) v).symm
    exact key
  σ n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    induction x using Quotient.ind with | _ p => ?_
    obtain ⟨b, v⟩ := p
    have key : toSphereApp (n + 1) k (Quotient.mk _ (b, Fin.snoc (α := fun _ => _) v t)) =
        lift (fun v => Fin.snoc (α := fun _ => _) v t)
          (toSphereApp n k (Quotient.mk _ (b, v))) := by
      cases b
      · rfl
      · exact (lift_normalize _ (suspension_interior_of_snoc (t := t)) v).symm
    exact key

/-- The levelwise map `S → Σ^∞S⁰`. -/
noncomputable def ofSphere : sphereSpectrum ⟶ suspensionSpectrum sphereZero sphereZeroBase where
  app n :=
    { app k := TypeCat.ofHom (ofSphereApp n k)
      naturality k k' θ := by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        have key : ofSphereApp n k' (lift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) x) =
            (smashCube sphereZero sphereZeroBase n).map θ (ofSphereApp n k x) := by
          cases x with
          | none => exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
          | some v => exact ofSphereApp_normalize n k' _
        exact key }
  base _ := rfl
  act n γ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have key : ofSphereApp n k (lift (fun v i => v (γ.symm i)) x) =
        (smashCubePerm sphereZero sphereZeroBase n γ).app k (ofSphereApp n k x) := by
      cases x with
      | none => rfl
      | some v => exact ofSphereApp_normalize n k _
    exact key
  σ n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    have key : ofSphereApp (n + 1) k (lift (fun v => Fin.snoc (α := fun _ => _) v t) x) =
        (smashCubeSnoc sphereZero sphereZeroBase n).app k (ofSphereApp n k x, t) := by
      cases x with
      | none => exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
      | some v => exact ofSphereApp_normalize (n + 1) k _
    exact key

/-- Test (`Σ^∞S⁰ = S`): the suspension spectrum of `S⁰ = {false, true}` based at `false` is
isomorphic, as a symmetric spectrum of simplicial sets, to the simplicial sphere spectrum
`Sⁿ = Δ[1]ⁿ/∂`, by `(true, v) ↦ [v]` compatibly with the `Σn`-actions and the structure maps. -/
theorem suspensionSpectrum_sphereZero_iso :
    Nonempty (suspensionSpectrum sphereZero sphereZeroBase ≅ sphereSpectrum) := by
  refine ⟨{ hom := toSphere, inv := ofSphere, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · refine SymmetricSpectrum.Hom.ext (funext fun n => NatTrans.ext (funext fun k =>
      ConcreteCategory.hom_ext _ _ fun x => ?_))
    induction x using Quotient.ind with | _ p => ?_
    obtain ⟨b, v⟩ := p
    have key : ofSphereApp n k (toSphereApp n k (Quotient.mk _ (b, v))) =
        Quotient.mk _ (b, v) := by
      cases b
      · exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
      · exact ofSphereApp_normalize n k v
    exact key
  · refine SymmetricSpectrum.Hom.ext (funext fun n => NatTrans.ext (funext fun k =>
      ConcreteCategory.hom_ext _ _ fun x => ?_))
    have key : toSphereApp n k (ofSphereApp n k x) = x := by
      cases x with
      | none => rfl
      | some v => exact normalize_of_interior v.1 v.2
    exact key

end SSet.SymmetricSpectrum.Sanity

namespace SSet.SymmetricRingSpectrum.Sanity

open Simplicial

/-- Characterisation: the structure map `σₙ = μₙ,₁ ∘ (Sⁿ ∧ ι₁)` of the simplicial sphere ring
spectrum is the structure map of the simplicial sphere spectrum, appending the circle
coordinate. -/
theorem sphere_σ_eq_μ (n : ℕ) :
    (sphereSpectrum.R n ◁ sphereSpectrum.ι₁) ≫ sphereSpectrum.μ n 1 (n + 1) rfl =
      SSet.SymmetricSpectrum.sphereSpectrum.{u}.σ n := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
  have key : OpenCube.mul rfl x (OpenCube.normalize fun _ => t) =
      OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) x := by
    cases x with
    | none => rfl
    | some v =>
      refine ((congrArg (OpenCube.mul rfl · (OpenCube.normalize fun _ => t))
        (SymmetricSpectrum.Sanity.normalize_of_interior v.1 v.2)).symm.trans
          (SymmetricSpectrum.Sanity.normalize_append rfl v.1 fun _ => t).symm).trans
            (congrArg OpenCube.normalize (funext fun i => ?_))
      exact congrFun (Fin.append_right_eq_snoc v.1 fun _ => t) i
  exact key

end SSet.SymmetricRingSpectrum.Sanity

namespace SSet.SymmetricSpectrum.Sanity

open CartesianMonoidalCategory Simplicial Opposite

/-- Characterisation (based loops): a `0`-simplex of `Ω L` is a `1`-simplex of `L` whose two
faces are the base vertex; `ω ↦ ω(*, ι)` with inverse `e ↦ (p, s) ↦ e(s)`. -/
theorem loopLevel_zero_equiv (L : SSet.{u}) (ℓ : 𝟙_ SSet.{u} ⟶ L) :
    Nonempty ((loopLevel L ℓ).obj (op ⦋0⦌) ≃
      {e : L _⦋1⦌ // L.δ 0 e = ℓ.app (op ⦋0⦌) PUnit.unit ∧
        L.δ 1 e = ℓ.app (op ⦋0⦌) PUnit.unit}) := by
  have hΔ : ∀ {X : SSet.{u}} (f g : X ⟶ Δ[0]), f = g := fun f g =>
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
      stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  have hb : yonedaEquiv.symm (ℓ.app (op ⦋0⦌) PUnit.unit) = toUnit Δ[0] ≫ ℓ :=
    yonedaEquiv.symm_apply_eq.2 rfl
  let c : Δ[1] ⟶ Δ[0] := stdSimplex.σ 0
  have hs : (snd Δ[0] Δ[1] ≫ lift c (𝟙 Δ[1])) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (hΔ _ _) (by
      rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
  refine ⟨{ toFun := fun ω => ⟨yonedaEquiv (lift c (𝟙 _) ≫ ω.1), ?_⟩
            invFun := fun e => ⟨snd _ _ ≫ yonedaEquiv.symm e.1, ?_⟩
            left_inv := fun ω => Subtype.ext ?_
            right_inv := fun e => Subtype.ext ?_ }⟩
  · have hf (i : Fin 2) : L.δ i (yonedaEquiv (lift c (𝟙 _) ≫ ω.1)) =
        ℓ.app (op ⦋0⦌) PUnit.unit := by
      have hι : stdSimplex.δ i ≫ lift c (𝟙 Δ[1]) =
          lift (𝟙 Δ[0]) (boundary.ι i) ≫ (Δ[0] ◁ (∂Δ[1]).ι) :=
        CartesianMonoidalCategory.hom_ext _ _ (hΔ _ _) (by
          rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
            lift_snd_assoc]
          rfl)
      have e : stdSimplex.δ i ≫ lift c (𝟙 Δ[1]) ≫ ω.1 = toUnit _ ≫ ℓ := by
        rw [← Category.assoc, hι, Category.assoc, ω.2, ← Category.assoc,
          toUnit_unique (_ ≫ toUnit _) (toUnit _)]
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      change yonedaEquiv (stdSimplex.δ i ≫ lift c (𝟙 Δ[1]) ≫ ω.1) = _
      rw [e, ← hb]
      exact yonedaEquiv.apply_symm_apply _
    exact ⟨hf 0, hf 1⟩
  · have hd : (∂Δ[1]).ι ≫ yonedaEquiv.symm e.1 = toUnit _ ≫ ℓ := by
      refine boundary.hom_ext fun i => ?_
      rw [← Category.assoc]
      change stdSimplex.δ i ≫ yonedaEquiv.symm e.1 = _
      have hδ : L.δ i e.1 = ℓ.app (op ⦋0⦌) PUnit.unit := by
        fin_cases i
        exacts [e.2.1, e.2.2]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, hδ, hb, ← Category.assoc,
        toUnit_unique (_ ≫ toUnit _) (toUnit _)]
    rw [whiskerLeft_snd_assoc, hd, ← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  · change snd _ _ ≫ yonedaEquiv.symm (yonedaEquiv (lift c (𝟙 _) ≫ ω.1)) = ω.1
    rw [Equiv.symm_apply_apply, ← Category.assoc, hs, Category.id_comp]
  · change yonedaEquiv (lift c (𝟙 _) ≫ snd _ _ ≫ yonedaEquiv.symm e.1) = e.1
    rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

end SSet.SymmetricSpectrum.Sanity
