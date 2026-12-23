import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe
import Mathlib.CategoryTheory.Action.Basic

/-!
# The subrepresentations of a universe without fixed vectors

The finite-dimensional subrepresentations `V` of a universe `U` with `V^H = 0`, for a subgroup `H`
of the group that acts on `U`, and the finite families of them. These are the index categories of
the homotopy colimits that define geometric fixed points.

## Main definitions

* `ComplementaryLemmas.FreePart`: the poset of the subrepresentations `V` with `V^H = 0`.
* `ComplementaryLemmas.PosetFamily`: the category of finite families of elements of a poset, along
  injections.
* `ComplementaryLemmas.freePartRep`, `ComplementaryLemmas.familyRep`: the representations `V` and `⊕ᵢ Vᵢ`.
-/

namespace ComplementaryLemmas

universe u w

open CategoryTheory CoordinateFree

noncomputable section

section Sums

variable {m n : ℕ} {V : Fin m → Type u} {W : Fin n → Type u}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace ℝ (W j)]

/-- The family on the bigger index set that is `φᵢ xᵢ` at `f i` and `0` elsewhere. -/
def extendFamily (f : Fin m ↪ Fin n) (φ : ∀ i, V i →ₗᵢ[ℝ] W (f i)) (x : PiLp 2 V) : PiLp 2 W :=
  WithLp.toLp 2 (∑ i, Pi.single (f i) (φ i (x i)))

theorem extendFamily_apply (f : Fin m ↪ Fin n) (φ : ∀ i, V i →ₗᵢ[ℝ] W (f i)) (x : PiLp 2 V)
    (i : Fin m) : extendFamily f φ x (f i) = φ i (x i) := by
  rw [extendFamily, PiLp.toLp_apply, Finset.sum_apply,
    Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne (f.injective.ne hj.symm) _) (by simp),
    Pi.single_eq_same]

theorem extendFamily_apply_of_notMem (f : Fin m ↪ Fin n) (φ : ∀ i, V i →ₗᵢ[ℝ] W (f i))
    (x : PiLp 2 V) {j : Fin n} (hj : j ∉ Set.range f) : extendFamily f φ x j = 0 := by
  rw [extendFamily, PiLp.toLp_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun h => hj ⟨i, h.symm⟩) _

/-- A family of vectors that agrees with `φᵢ xᵢ` at `f i` and is `0` elsewhere is the extension. -/
theorem eq_extendFamily (f : Fin m ↪ Fin n) (φ : ∀ i, V i →ₗᵢ[ℝ] W (f i)) (x : PiLp 2 V)
    {y : PiLp 2 W} (h : ∀ i, y (f i) = φ i (x i)) (h₀ : ∀ j ∉ Set.range f, y j = 0) :
    y = extendFamily f φ x :=
  WithLp.ofLp_injective 2 <| funext fun j => by
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      exact (h i).trans (extendFamily_apply f φ x i).symm
    · exact (h₀ j hj).trans (extendFamily_apply_of_notMem f φ x hj).symm

/-- The isometry `⊕ᵢ Vᵢ → ⊕ⱼ Wⱼ` of an injection `f` of the index sets and isometries
`Vᵢ → W_{f i}`. -/
def sumMap (f : Fin m ↪ Fin n) (φ : ∀ i, V i →ₗᵢ[ℝ] W (f i)) : PiLp 2 V →ₗᵢ[ℝ] PiLp 2 W where
  toFun := extendFamily f φ
  map_add' x y := by
    simp only [extendFamily, PiLp.add_apply, map_add, Pi.single_add, Finset.sum_add_distrib,
      WithLp.toLp_add]
  map_smul' r x := by
    simp only [extendFamily, PiLp.smul_apply, map_smul, Pi.single_smul, ← Finset.smul_sum,
      WithLp.toLp_smul, RingHom.id_apply]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine (Fintype.sum_of_injective f f.injective _ _ (fun j hj => ?_) fun i => ?_).symm
    · change ‖extendFamily f φ x j‖ ^ 2 = 0
      rw [extendFamily_apply_of_notMem f φ x hj, norm_zero, zero_pow two_ne_zero]
    · change _ = ‖extendFamily f φ x (f i)‖ ^ 2
      rw [extendFamily_apply, (φ i).norm_map]

theorem sumMap_comp {l : ℕ} {Z : Fin l → Type u} [∀ k, NormedAddCommGroup (Z k)]
    [∀ k, InnerProductSpace ℝ (Z k)] (f : Fin m ↪ Fin n) (φ : ∀ i, V i →ₗᵢ[ℝ] W (f i))
    (g : Fin n ↪ Fin l) (ψ : ∀ j, W j →ₗᵢ[ℝ] Z (g j)) :
    (sumMap g ψ).comp (sumMap f φ) = sumMap (f.trans g) fun i => (ψ (f i)).comp (φ i) := by
  refine LinearIsometry.ext fun x => eq_extendFamily _ _ _ (fun i => ?_) fun k hk => ?_
  · exact (extendFamily_apply g ψ _ (f i)).trans (congrArg (ψ (f i)) (extendFamily_apply f φ x i))
  · by_cases h : k ∈ Set.range g
    · obtain ⟨j, rfl⟩ := h
      refine (extendFamily_apply g ψ _ j).trans ?_
      refine (congrArg (ψ j) (extendFamily_apply_of_notMem f φ x fun ⟨i, hi⟩ => hk ⟨i, ?_⟩)).trans
        (map_zero _)
      exact congrArg g hi
    · exact extendFamily_apply_of_notMem g ψ _ h

end Sums

section Representations

variable {K : Type w} [Group K] [TopologicalSpace K]

/-- An orthogonal representation as an object with an action in the category of inner product
spaces. -/
def repAction (V : GInnerProductSpace.{w, u} K) : Action EuclideanSpaceCat.{u} K where
  V := V.toEuclideanSpaceCat
  ρ :=
    { toFun k := (V.act k).toLinearIsometry
      map_one' := congrArg LinearIsometryEquiv.toLinearIsometry (map_one V.act)
      map_mul' k l := congrArg LinearIsometryEquiv.toLinearIsometry (map_mul V.act k l) }

/-- The direct sum of a family of representations. -/
def sumRep {n : ℕ} (V : Fin n → GInnerProductSpace.{w, u} K) : GInnerProductSpace.{w, u} K where
  carrier := PiLp 2 fun i => V i
  act :=
    { toFun k := LinearIsometryEquiv.piLpCongrRight 2 fun i => (V i).act k
      map_one' := LinearIsometryEquiv.ext fun x => WithLp.ofLp_injective 2 <| funext fun i =>
        congrArg (fun e : V i ≃ₗᵢ[ℝ] V i => e (x i)) (map_one (V i).act)
      map_mul' k l := LinearIsometryEquiv.ext fun x => WithLp.ofLp_injective 2 <| funext fun i =>
        congrArg (fun e : V i ≃ₗᵢ[ℝ] V i => e (x i)) (map_mul (V i).act k l) }
  continuous_act x := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (V i).continuous_act (x i))

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse K U)
  (H : Subgroup K)

/-- The finite-dimensional subrepresentations `V` of a universe `U` with `V^H = 0`, ordered by
inclusion. -/
abbrev FreePart : Type u :=
  {V : 𝒰.indexingSet // ∀ v ∈ V.1, (∀ h ∈ H, 𝒰.act h v = v) → v = 0}

variable {𝒰 H}

/-- The representation `V`. -/
def FreePart.rep (V : FreePart 𝒰 H) : GInnerProductSpace.{w, u} K := 𝒰.subRep V.1.1 V.1.2

/-- The inclusion of a subrepresentation in a bigger one. -/
def FreePart.inclusion {V W : FreePart 𝒰 H} (h : V ≤ W) : V.rep →ₗᵢ[ℝ] W.rep where
  toLinearMap := Submodule.inclusion h
  norm_map' _ := rfl

variable (𝒰 H) in
/-- The diagram of the representations `V` and their inclusions. -/
def freePartRep : FreePart 𝒰 H ⥤ Action EuclideanSpaceCat.{u} K where
  obj V := repAction V.rep
  map h :=
    { hom := FreePart.inclusion (leOfHom h)
      comm _ := rfl }

/-- The finite families `(Vᵢ)`, `i < n`, of elements of a poset. -/
def PosetFamily (P : Type u) : Type u := Σ n : ℕ, Fin n → P

/-- The family with the given members. -/
def PosetFamily.mk {P : Type u} (n : ℕ) (V : Fin n → P) : PosetFamily P := ⟨n, V⟩

/-- The number of members. -/
def PosetFamily.card {P : Type u} (V : PosetFamily P) : ℕ := V.1

/-- The members. -/
def PosetFamily.obj {P : Type u} (V : PosetFamily P) (i : Fin V.card) : P := V.2 i

/-- The morphisms of families `(Vᵢ) → (Wⱼ)`: the injections `f` of the index sets with
`Vᵢ ≤ W_{f i}`. -/
def PosetFamily.Hom {P : Type u} [Preorder P] (V W : PosetFamily P) : Type u :=
  {f : ULift.{u} (Fin V.card ↪ Fin W.card) // ∀ i, V.obj i ≤ W.obj (f.down i)}

section PosetFamily

variable {P : Type u} [Preorder P] {V W : PosetFamily P}

/-- The morphism of an injection. -/
def PosetFamily.Hom.mk (f : Fin V.card ↪ Fin W.card) (h : ∀ i, V.obj i ≤ W.obj (f i)) :
    PosetFamily.Hom V W := ⟨⟨f⟩, h⟩

/-- The injection of the index sets. -/
def PosetFamily.Hom.toEmbedding (f : PosetFamily.Hom V W) : Fin V.card ↪ Fin W.card := f.1.down

theorem PosetFamily.Hom.le (f : PosetFamily.Hom V W) (i : Fin V.card) :
    V.obj i ≤ W.obj (f.toEmbedding i) :=
  f.2 i

instance : SmallCategory (PosetFamily P) where
  Hom := PosetFamily.Hom
  id _ := .mk (.refl _) fun _ => le_rfl
  comp f g := .mk (f.toEmbedding.trans g.toEmbedding) fun i => (f.le i).trans (g.le _)

end PosetFamily

/-- The representation `⊕ᵢ Vᵢ`. -/
def PosetFamily.rep (V : PosetFamily (FreePart 𝒰 H)) : GInnerProductSpace.{w, u} K :=
  sumRep fun i => (V.obj i).rep

/-- The map `⊕ᵢ Vᵢ → ⊕ⱼ Wⱼ` of a morphism of families. -/
def PosetFamily.Hom.sum {V W : PosetFamily (FreePart 𝒰 H)} (f : V ⟶ W) : V.rep →ₗᵢ[ℝ] W.rep :=
  sumMap (V := fun i => (V.obj i).rep) (W := fun j => (W.obj j).rep) (PosetFamily.Hom.toEmbedding f)
    fun i => FreePart.inclusion (PosetFamily.Hom.le f i)

theorem PosetFamily.Hom.sum_act {V W : PosetFamily (FreePart 𝒰 H)} (f : V ⟶ W) (k : K) (x : V.rep) :
    PosetFamily.Hom.sum f (V.rep.act k x) = W.rep.act k (PosetFamily.Hom.sum f x) := by
  refine (eq_extendFamily (V := fun i => (V.obj i).rep) (W := fun j => (W.obj j).rep)
    (PosetFamily.Hom.toEmbedding f) (fun i => FreePart.inclusion (PosetFamily.Hom.le f i)) _
    (fun i => ?_) fun j hj => ?_).symm
  · exact congrArg ((W.obj _).rep.act k) (extendFamily_apply (V := fun i => (V.obj i).rep)
      (W := fun j => (W.obj j).rep) (PosetFamily.Hom.toEmbedding f)
      (fun i => FreePart.inclusion (PosetFamily.Hom.le f i)) x i)
  · exact (congrArg ((W.obj j).rep.act k) (extendFamily_apply_of_notMem
      (V := fun i => (V.obj i).rep) (W := fun j => (W.obj j).rep) (PosetFamily.Hom.toEmbedding f)
      (fun i => FreePart.inclusion (PosetFamily.Hom.le f i)) x hj)).trans
        (map_zero ((W.obj j).rep.act k))

theorem PosetFamily.Hom.sum_id (V : PosetFamily (FreePart 𝒰 H)) (x : V.rep) :
    PosetFamily.Hom.sum (𝟙 V) x = x :=
  (eq_extendFamily (V := fun i => (V.obj i).rep) (W := fun j => (V.obj j).rep) (.refl _)
    (fun _ => FreePart.inclusion le_rfl) x (fun _ => rfl) fun j hj => (hj ⟨j, rfl⟩).elim).symm

theorem PosetFamily.Hom.sum_comp {V W Z : PosetFamily (FreePart 𝒰 H)} (f : V ⟶ W) (g : W ⟶ Z) :
    PosetFamily.Hom.sum (f ≫ g) = (PosetFamily.Hom.sum g).comp (PosetFamily.Hom.sum f) :=
  (sumMap_comp (V := fun i => (V.obj i).rep) (W := fun j => (W.obj j).rep)
    (Z := fun k => (Z.obj k).rep) (PosetFamily.Hom.toEmbedding f)
    (fun i => FreePart.inclusion (PosetFamily.Hom.le f i)) (PosetFamily.Hom.toEmbedding g)
    fun j => FreePart.inclusion (PosetFamily.Hom.le g j)).symm

variable (𝒰 H) in
/-- The diagram of the representations `⊕ᵢ Vᵢ`. -/
def familyRep : PosetFamily (FreePart 𝒰 H) ⥤ Action EuclideanSpaceCat.{u} K where
  obj V := repAction V.rep
  map f :=
    { hom := PosetFamily.Hom.sum f
      comm k := LinearIsometry.ext (PosetFamily.Hom.sum_act f k) }
  map_id V := Action.hom_ext _ _ (LinearIsometry.ext (PosetFamily.Hom.sum_id V))
  map_comp f g := Action.hom_ext _ _ (PosetFamily.Hom.sum_comp f g)

/-- The family without members. -/
def emptyFamily (P : Type u) : PosetFamily P := .mk 0 Fin.elim0

instance : Subsingleton ((familyRep 𝒰 H).obj (emptyFamily _)).V :=
  ⟨fun _ _ => WithLp.ofLp_injective 2 (funext fun i => i.elim0)⟩

/-- The family with the single member `V`. -/
def singleFamily : FreePart 𝒰 H ⥤ PosetFamily (FreePart 𝒰 H) where
  obj V := .mk 1 fun _ => V
  map h := .mk (.refl _) fun _ => leOfHom h

/-- The vector of the sum over one member that a vector of this member is. -/
def singleVector (V : FreePart 𝒰 H) : V.rep →ₗᵢ[ℝ] (singleFamily.obj V).rep where
  toFun x := WithLp.toLp 2 fun _ => x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    refine (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 => V.rep) _).trans ?_
    exact Fin.sum_univ_one _

variable (𝒰 H) in
/-- The representation `V` as the sum over the family with the single member `V`. -/
def singleRep : freePartRep 𝒰 H ⟶ singleFamily ⋙ familyRep 𝒰 H where
  app V :=
    { hom := singleVector V
      comm _ := rfl }
  naturality V W h := Action.hom_ext _ _ <| LinearIsometry.ext fun x =>
    eq_extendFamily (V := fun _ : Fin 1 => V.rep) (W := fun _ : Fin 1 => W.rep) (.refl _)
      (fun _ => FreePart.inclusion (leOfHom h)) (WithLp.toLp 2 fun _ => x) (fun _ => rfl)
      fun j hj => (hj ⟨j, rfl⟩).elim

end Representations

end

end ComplementaryLemmas
