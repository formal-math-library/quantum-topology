import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.IsTensorProduct

/-!
# The relative determinant of two lattices

Let `A` be an algebra over `R` with an ideal `J`, and let two `A`-modules `N₀` and `N₁` come with
the pairs on which they agree, as two lattices in one module do.  For every lattice `L` contained in
both, an element of the relative determinant gives a map `det (N₀ / L) → det (N₁ / L)`, and for a
smaller lattice `L'` the same map times the identity of `det (L / L')`.

## Main definitions

* `LanglandsStatement.relativeDetLine R J Γ`: the relative determinant.
* `LanglandsStatement.RelativeDet.IsPushedBy`, `IsExtensionOf`, `IsComposite`: its canonical maps,
  for a change of parameters, for a larger disc and for three lattices.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement

namespace RelativeDet

variable (R : Type u) [CommRing R]

/-- The determinant of a finite projective module, its top exterior power: the elements of the
exterior algebra that every vector kills. -/
def determinant (M : Type u) [AddCommGroup M] [Module R M] : Submodule R (ExteriorAlgebra R M) where
  carrier := {x | ∀ v : M, ExteriorAlgebra.ι R v * x = 0}
  zero_mem' _ := mul_zero _
  add_mem' hx hy v := by rw [mul_add, hx, hy, add_zero]
  smul_mem' c x hx v := by rw [mul_smul_comm, hx, smul_zero]

variable {A : Type u} [CommRing A] [Algebra R A]

/-- A submodule that is a lattice: the quotient is finite projective over `R`, and it holds a power
of `J` times the module. -/
abbrev IsLattice (J : Ideal A) {N : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] (L : Submodule A N) : Prop :=
  Module.Finite R (N ⧸ L) ∧ Module.Projective R (N ⧸ L) ∧ ∃ n : ℕ, J ^ n • ⊤ ≤ L

variable {N₀ N₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]

/-- A lattice contained in two modules with agreeing pairs `Γ`, as the pairs in it. -/
abbrev CommonLattice (J : Ideal A) (Γ : Submodule A (N₀ × N₁)) : Type u :=
  {L : Submodule A (N₀ × N₁) // L ≤ Γ ∧ IsLattice R J (L.map (LinearMap.fst A N₀ N₁)) ∧
    IsLattice R J (L.map (LinearMap.snd A N₀ N₁))}

variable {R} {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}

namespace CommonLattice

/-- The pairs in the lattice. -/
abbrev pairs (L : CommonLattice R J Γ) : Submodule A (N₀ × N₁) :=
  L.1

/-- The lattice in the first module. -/
abbrev left (L : CommonLattice R J Γ) : Submodule A N₀ :=
  L.pairs.map (LinearMap.fst A N₀ N₁)

/-- The lattice in the second module. -/
abbrev right (L : CommonLattice R J Γ) : Submodule A N₁ :=
  L.pairs.map (LinearMap.snd A N₀ N₁)

end CommonLattice

/-- The class of an element of the exterior algebra modulo a submodule. -/
abbrev classOf {N : Type u} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    (L : Submodule A N) : ExteriorAlgebra R N →ₐ[R] ExteriorAlgebra R (N ⧸ L) :=
  ExteriorAlgebra.map (L.mkQ.restrictScalars R)

variable (R) in
/-- For every lattice contained in both modules a map of the determinants of the quotients. -/
abbrev Family (J : Ideal A) (Γ : Submodule A (N₀ × N₁)) : Type u :=
  ∀ L : CommonLattice R J Γ, determinant R (N₀ ⧸ L.left) →ₗ[R] determinant R (N₁ ⧸ L.right)

/-- Families are added at every lattice. Its name keeps the types of what follows small. -/
abbrev Family.addCommMonoid : AddCommMonoid (Family R J Γ) :=
  inferInstance

/-- Families are multiplied by scalars at every lattice. -/
abbrev Family.module : Module R (Family R J Γ) :=
  inferInstance

/-- The map for the lattice `L` carries the class of `x` to the class of `y`. -/
def Carries (ω : Family R J Γ) (L : CommonLattice R J Γ) (x : ExteriorAlgebra R N₀)
    (y : ExteriorAlgebra R N₁) : Prop :=
  ∃ hx : classOf L.left x ∈ determinant R (N₀ ⧸ L.left),
    (ω L ⟨_, hx⟩ : ExteriorAlgebra R (N₁ ⧸ L.right)) = classOf L.right y

/-- Representatives of an element of `det (N / f L)` and of one of `det (L / L')` have as product a
representative of an element of `det (N / f L')`. -/
theorem classOf_mul_mem {M N : Type u} [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    (f : M →ₗ[A] N) {L L' : Submodule A M} (hL : Module.Projective R (N ⧸ L.map f))
    {x : ExteriorAlgebra R N} (hx : classOf (L.map f) x ∈ determinant R (N ⧸ L.map f))
    {u : ExteriorAlgebra R L}
    (hu : classOf (L'.submoduleOf L) u ∈ determinant R (L ⧸ L'.submoduleOf L)) :
    classOf (L'.map f) (x *
        ExteriorAlgebra.map (f.restrictScalars R ∘ₗ L.subtype.restrictScalars R) u) ∈
      determinant R (N ⧸ L'.map f) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property ((L.map f).mkQ.restrictScalars R)
    LinearMap.id (L.map f).mkQ_surjective
  let I := L'.map f
  let W : Set (ExteriorAlgebra R (N ⧸ I)) :=
    {e | ∀ k ∈ L.map f, classOf I (ExteriorAlgebra.ι R k) * e = 0}
  have key (z : ExteriorAlgebra R N) : ∀ e ∈ W, classOf I z * e ∈ W ∧
      classOf I z * e = classOf I (ExteriorAlgebra.map s (classOf (L.map f) z)) * e := by
    induction z using ExteriorAlgebra.induction with
    | algebraMap r =>
      refine fun e he => ⟨fun k hk => ?_, by simp only [AlgHom.commutes]⟩
      rw [AlgHom.commutes, ← Algebra.smul_def, mul_smul_comm, he k hk, smul_zero]
    | ι v =>
      refine fun e he => ⟨fun k hk => ?_, ?_⟩
      · rw [← mul_assoc, ← map_mul, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _),
          map_neg, map_mul, neg_mul, mul_assoc, he k hk, mul_zero, neg_zero]
      · rw [← sub_eq_zero, ← sub_mul, ← map_sub, ExteriorAlgebra.map_apply_ι,
          ExteriorAlgebra.map_apply_ι, ← map_sub]
        exact he _ ((Submodule.Quotient.eq _).1 (LinearMap.congr_fun hs ((L.map f).mkQ v)).symm)
    | mul a b ha hb =>
      refine fun e he => ⟨?_, ?_⟩
      · rw [map_mul, mul_assoc]
        exact (ha _ (hb e he).1).1
      · rw [map_mul, mul_assoc, (ha _ (hb e he).1).2, (hb e he).2]
        simp only [map_mul, mul_assoc]
    | add a b ha hb =>
      refine fun e he => ⟨fun k hk => ?_, by simp only [map_add, add_mul, (ha e he).2, (hb e he).2]⟩
      rw [map_add, add_mul, mul_add, (ha e he).1 k hk, (hb e he).1 k hk, add_zero]
  have hW : classOf I
      (ExteriorAlgebra.map (f.restrictScalars R ∘ₗ L.subtype.restrictScalars R) u) ∈ W := by
    rintro _ ⟨k, hk, rfl⟩
    let q := LinearMap.restrictScalars R
      ((L'.submoduleOf L).mapQ I (f ∘ₗ L.subtype) fun v hv => ⟨v.1, hv, rfl⟩)
    have hq : (ExteriorAlgebra.map q).comp (classOf (L'.submoduleOf L)) =
        (classOf I).comp
          (ExteriorAlgebra.map (f.restrictScalars R ∘ₗ L.subtype.restrictScalars R)) := by
      rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map]
      rfl
    have h := congrArg (ExteriorAlgebra.map q) (hu ((L'.submoduleOf L).mkQ ⟨k, hk⟩))
    rw [map_mul, map_zero, ExteriorAlgebra.map_apply_ι] at h
    rw [ExteriorAlgebra.map_apply_ι]
    exact (congrArg (_ * ·) (AlgHom.congr_fun hq u)).symm.trans h
  intro w
  obtain ⟨v, rfl⟩ := I.mkQ_surjective w
  have h := (key (ExteriorAlgebra.ι R v * x) _ hW).2
  rw [map_mul (classOf (L.map f)), ExteriorAlgebra.map_apply_ι] at h
  rw [map_mul, ← mul_assoc]
  refine (congrArg (· * _) ?_).trans (h.trans ?_)
  · rw [map_mul, ExteriorAlgebra.map_apply_ι]
    rfl
  · erw [hx ((L.map f).mkQ v), map_zero, map_zero, zero_mul]

/-- For a smaller lattice `L'` the map is the one for `L` times the identity of `det (L / L')`. -/
def IsCompatible (ω : Family R J Γ) : Prop :=
  ∀ L L' : CommonLattice R J Γ, L'.pairs ≤ L.pairs → ∀ u : ExteriorAlgebra R L.pairs,
    classOf (L'.pairs.submoduleOf L.pairs) u ∈ determinant R (L.pairs ⧸ _) →
      ∀ x, classOf L.left x ∈ determinant R (N₀ ⧸ L.left) → ∃ y, Carries ω L x y ∧
        Carries ω L' (x * ExteriorAlgebra.map (.fst R N₀ N₁ ∘ₗ L.pairs.subtype.restrictScalars R) u)
          (y * ExteriorAlgebra.map (.snd R N₀ N₁ ∘ₗ L.pairs.subtype.restrictScalars R) u)

end RelativeDet

open RelativeDet

attribute [local instance] Family.addCommMonoid Family.module

variable (R : Type u) [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]

/-- **The relative determinant** of two lattices over `R`, with their agreeing pairs `Γ`: the line
`Hom(det(Λ₁/L), det(Λ₂/L)) = det(Λ₂/L) ⊗ det(Λ₁/L)⁻¹` of a lattice `L` contained in both, made
independent of `L` by taking the compatible families over all of them.  If a lattice `N` contains
both, it is `det(N/Λ₁) ⊗ det(N/Λ₂)⁻¹`, the line by which the source defines it, by exactly one
isomorphism that agrees with the products in the determinants
(`LanglandsStatement.RelativeDet.existsUnique_equiv_largerLattice`).  If any two such `L` contain a
third, as they do in one Tate space, the value of a family at one `L` is any linear map
`det(Λ₁/L) → det(Λ₂/L)`, and it determines the family
(`LanglandsStatement.RelativeDet.bijective_valueAt`).  The sources take lattices in one Tate space.
Here they are any modules over any algebra `A` over a commutative ring `R`, with any ideal `J` and
any agreeing pairs, and `L` is an `A`-submodule.

See more: glc-ii-kac-moody-fle p.107
See more: zhu-intro-affine-grassmannians p.19
Convention: Hom(det(Λ₁/L), det(Λ₂/L)) over common L holding a power of J times each lattice, quotients finite projective; agreeing pairs stand for intersections; det(Λ₁|Λ₂), opposite to (10.5); pairs with no common L, which lattices in one Tate space always have, get zero, a default. -/
def relativeDetLine (J : Ideal A) (Γ : Submodule A (N₀ × N₁)) : Submodule R (Family R J Γ) where
  carrier := {ω | IsCompatible ω}
  zero_mem' L L' _ u hu x hx := ⟨0, ⟨hx, by simp⟩, classOf_mul_mem (.fst A N₀ N₁)
    L.2.2.1.2.1 hx hu, by simp⟩
  add_mem' {ω ω'} hω hω' L L' h u hu x hx := by
    obtain ⟨y, ⟨_, hy⟩, hxu, hy'⟩ := hω L L' h u hu x hx
    obtain ⟨z, ⟨_, hz⟩, _, hz'⟩ := hω' L L' h u hu x hx
    exact ⟨y + z, ⟨hx, by rw [map_add, ← hy, ← hz]; rfl⟩, hxu, by
      rw [add_mul, map_add, ← hy', ← hz']; rfl⟩
  smul_mem' c ω hω L L' h u hu x hx := by
    obtain ⟨y, ⟨_, hy⟩, hxu, hy'⟩ := hω L L' h u hu x hx
    exact ⟨c • y, ⟨hx, by rw [map_smul, ← hy]; rfl⟩, hxu, by
      rw [smul_mul_assoc, map_smul, ← hy']; rfl⟩

namespace RelativeDet

section Change

variable {R} {R' : Type u} [CommRing R'] {σ : R →+* R'}

/-- The map of exterior algebras of a semilinear map. -/
def exteriorMap {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    (f : M →ₛₗ[σ] M') : ExteriorAlgebra R M →+* ExteriorAlgebra R' M' :=
  letI : Algebra R (ExteriorAlgebra R' M') := Algebra.compHom _ σ
  let g : M →ₗ[R] ExteriorAlgebra R' M' :=
    { toFun := fun v => ExteriorAlgebra.ι R' (f v)
      map_add' := fun v w => by rw [map_add, map_add]
      map_smul' := fun c v => by rw [map_smulₛₗ, map_smul]; rfl }
  (ExteriorAlgebra.lift R ⟨g, fun v => ExteriorAlgebra.ι_sq_zero (f v)⟩ :
    ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R' M').toRingHom

variable {A' : Type u} [CommRing A'] [Algebra R' A']
  {N₀' N₁' : Type u} [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀'] [IsScalarTower R' A' N₀']
  [AddCommGroup N₁'] [Module A' N₁'] [Module R' N₁'] [IsScalarTower R' A' N₁']
  {J : Ideal A} {J' : Ideal A'} {Γ : Submodule A (N₀ × N₁)} {Γ' : Submodule A' (N₀' × N₁')}

/-- Through the semilinear map `f`, the quotient by `L'` is the quotient by `L` with scalars
extended. -/
def IsExtendedQuotient (f : N₀ →ₛₗ[σ] N₀') (L : Submodule A N₀) (L' : Submodule A' N₀') : Prop :=
  letI : Algebra R R' := σ.toAlgebra
  letI : Module R (N₀' ⧸ L') := Module.compHom _ σ
  haveI : IsScalarTower R R' (N₀' ⧸ L') := ⟨fun r s v => mul_smul (σ r) s v⟩
  ∃ g : N₀ ⧸ L →ₗ[R] N₀' ⧸ L', (∀ v, g (L.mkQ v) = L'.mkQ (f v)) ∧ IsBaseChange R' g

/-- The lattice `L'` is the image of `L` under maps of the two modules. -/
abbrev CommonLattice.IsImage (f₀ : N₀ →ₛₗ[σ] N₀') (f₁ : N₁ →ₛₗ[σ] N₁')
    (L : CommonLattice R J Γ) (L' : CommonLattice R' J' Γ') : Prop :=
  (∀ p ∈ L.pairs, (f₀ p.1, f₁ p.2) ∈ L'.pairs) ∧ IsExtendedQuotient f₀ L.left L'.left ∧
    IsExtendedQuotient f₁ L.right L'.right

/-- The element `ω'` of the relative determinant of the target lattices is the image of `ω` under
semilinear maps of the lattices, as the canonical isomorphisms of the lines for a change of algebra
and for an isomorphism of lattices send it: every lattice `L` contained in the first two has an
image `L'` contained in the others, the quotients by `L'` being the base changes of those by `L`,
for which `ω'` carries the images of what `ω` carries for `L`.  If every `L` has such an image and
`f₀` has a dense one, for a change of algebra this is the graph of an isomorphism of the second line
with the first one, its scalars extended
(`LanglandsStatement.RelativeDet.existsUnique_isPushedBy_baseChange`), and isomorphisms of the
lattices give exactly one isomorphism of the lines
(`LanglandsStatement.RelativeDet.existsUnique_isPushedBy_equiv`).  The semilinear maps may be any,
and so may the rings and modules, as for `relativeDetLine`.

See more: zhu-intro-affine-grassmannians p.19
Convention: pullback of the line along a map of algebras or an isomorphism of lattices, as a relation on elements; it asks for the lattice `L'`, which for a base change is the one spanned by the image. -/
def IsPushedBy (f₀ : N₀ →ₛₗ[σ] N₀') (f₁ : N₁ →ₛₗ[σ] N₁') (ω : Family R J Γ) (ω' : Family R' J' Γ') :
    Prop :=
  ∀ L : CommonLattice R J Γ, ∃ L' : CommonLattice R' J' Γ', L.IsImage f₀ f₁ L' ∧
    ∀ x y, Carries ω L x y → Carries ω' L' (exteriorMap f₀ x) (exteriorMap f₁ y)

theorem exteriorMap_ι {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    (f : M →ₛₗ[σ] M') (v : M) :
    exteriorMap f (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R' (f v) := by
  let _ : Algebra R (ExteriorAlgebra R' M') := Algebra.compHom _ σ
  exact ExteriorAlgebra.lift_ι_apply R _ _ v

theorem exteriorMap_algebraMap {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R' M'] (f : M →ₛₗ[σ] M') (r : R) :
    exteriorMap f (algebraMap R _ r) = algebraMap R' _ (σ r) := by
  let _ : Algebra R (ExteriorAlgebra R' M') := Algebra.compHom _ σ
  exact AlgHom.commutes _ r

/-- The map of exterior algebras of a composite is the composite. -/
theorem exteriorMap_comp {R'' : Type u} [CommRing R''] {τ : R' →+* R''} {ν : R →+* R''}
    (hν : ∀ r, ν r = τ (σ r)) {M M' M'' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R' M'] [AddCommGroup M''] [Module R'' M''] {f : M →ₛₗ[σ] M'} {g : M' →ₛₗ[τ] M''}
    {h : M →ₛₗ[ν] M''} (e : ∀ v, h v = g (f v)) (x : ExteriorAlgebra R M) :
    exteriorMap g (exteriorMap f x) = exteriorMap h x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp only [exteriorMap_algebraMap, hν]
  | ι v => simp only [exteriorMap_ι, e]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The map of exterior algebras of a map that changes nothing. -/
theorem exteriorMap_of_id {σ : R →+* R} (hσ : ∀ r, σ r = r) {M : Type u} [AddCommGroup M]
    [Module R M] {f : M →ₛₗ[σ] M} (hf : ∀ v, f v = v) (x : ExteriorAlgebra R M) :
    exteriorMap f x = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp only [exteriorMap_algebraMap, hσ]
  | ι v => simp only [exteriorMap_ι, hf]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem IsExtendedQuotient.comp {R'' : Type u} [CommRing R''] {A'' : Type u} [CommRing A'']
    [Algebra R'' A''] {N₀'' : Type u} [AddCommGroup N₀''] [Module A'' N₀''] [Module R'' N₀'']
    [IsScalarTower R'' A'' N₀''] {τ : R' →+* R''} {ν : R →+* R''} (hν : ∀ r, ν r = τ (σ r))
    {f : N₀ →ₛₗ[σ] N₀'} {g : N₀' →ₛₗ[τ] N₀''} {h : N₀ →ₛₗ[ν] N₀''} (e : ∀ v, h v = g (f v))
    {L : Submodule A N₀} {L' : Submodule A' N₀'} {L'' : Submodule A'' N₀''}
    (hf : IsExtendedQuotient f L L') (hg : IsExtendedQuotient g L' L'') :
    IsExtendedQuotient h L L'' := by
  obtain rfl : ν = τ.comp σ := RingHom.ext hν
  let _ : Algebra R R' := σ.toAlgebra
  let _ : Algebra R' R'' := τ.toAlgebra
  let _ : Algebra R R'' := (τ.comp σ).toAlgebra
  have _ : IsScalarTower R R' R'' := .of_algebraMap_eq fun _ => rfl
  let _ : Module R (N₀' ⧸ L') := Module.compHom _ σ
  let _ : Module R' (N₀'' ⧸ L'') := Module.compHom _ τ
  let _ : Module R (N₀'' ⧸ L'') := Module.compHom _ (τ.comp σ)
  have _ : IsScalarTower R R' (N₀' ⧸ L') := ⟨fun r s v => mul_smul (σ r) s v⟩
  have _ : IsScalarTower R' R'' (N₀'' ⧸ L'') := ⟨fun r s v => mul_smul (τ r) s v⟩
  have _ : IsScalarTower R R'' (N₀'' ⧸ L'') := ⟨fun r s v => mul_smul (τ (σ r)) s v⟩
  have _ : IsScalarTower R R' (N₀'' ⧸ L'') := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨a, ha, hab⟩ := hf
  obtain ⟨b, hb, hbb⟩ := hg
  exact ⟨(b.restrictScalars R).comp a, fun v => by
    rw [e, ← hb, ← ha]
    rfl, hab.comp hbb⟩

theorem IsExtendedQuotient.refl {σ : R →+* R} (hσ : ∀ r, σ r = r) {f : N₀ →ₛₗ[σ] N₀}
    (hf : ∀ v, f v = v) (L : Submodule A N₀) : IsExtendedQuotient f L L := by
  obtain rfl : σ = RingHom.id R := RingHom.ext hσ
  exact ⟨LinearMap.id, fun v => congrArg L.mkQ (hf v).symm,
    IsBaseChange.ofEquiv (LinearEquiv.refl R _)⟩

/-- Pushing twice is pushing by the composite. -/
theorem IsPushedBy.comp {R'' : Type u} [CommRing R''] {A'' : Type u} [CommRing A'']
    [Algebra R'' A''] {N₀'' N₁'' : Type u} [AddCommGroup N₀''] [Module A'' N₀''] [Module R'' N₀'']
    [IsScalarTower R'' A'' N₀''] [AddCommGroup N₁''] [Module A'' N₁''] [Module R'' N₁'']
    [IsScalarTower R'' A'' N₁''] {J'' : Ideal A''} {Γ'' : Submodule A'' (N₀'' × N₁'')}
    {σ : R →+* R'} {τ : R' →+* R''} {ν : R →+* R''} (hν : ∀ r, ν r = τ (σ r))
    {f₀ : N₀ →ₛₗ[σ] N₀'} {f₁ : N₁ →ₛₗ[σ] N₁'} {g₀ : N₀' →ₛₗ[τ] N₀''} {g₁ : N₁' →ₛₗ[τ] N₁''}
    {h₀ : N₀ →ₛₗ[ν] N₀''} {h₁ : N₁ →ₛₗ[ν] N₁''} (e₀ : ∀ v, h₀ v = g₀ (f₀ v))
    (e₁ : ∀ v, h₁ v = g₁ (f₁ v)) {ω : Family R J Γ} {ω' : Family R' J' Γ'}
    {ω'' : Family R'' J'' Γ''} (hf : IsPushedBy f₀ f₁ ω ω') (hg : IsPushedBy g₀ g₁ ω' ω'') :
    IsPushedBy h₀ h₁ ω ω'' := by
  intro L
  obtain ⟨L', hL', h'⟩ := hf L
  obtain ⟨L'', hL'', h''⟩ := hg L'
  refine ⟨L'', ⟨fun p hp => ?_, hL'.2.1.comp hν e₀ hL''.2.1, hL'.2.2.comp hν e₁ hL''.2.2⟩,
    fun x y hxy => ?_⟩
  · rw [e₀, e₁]
    exact hL''.1 _ (hL'.1 p hp)
  · rw [← exteriorMap_comp hν e₀, ← exteriorMap_comp hν e₁]
    exact h'' _ _ (h' x y hxy)

/-- Maps that change nothing push each element to itself. -/
theorem IsPushedBy.refl {σ : R →+* R} (hσ : ∀ r, σ r = r) {f₀ : N₀ →ₛₗ[σ] N₀}
    {f₁ : N₁ →ₛₗ[σ] N₁} (h₀ : ∀ v, f₀ v = v) (h₁ : ∀ v, f₁ v = v) (ω : Family R J Γ) :
    IsPushedBy f₀ f₁ ω ω := fun L =>
  ⟨L, ⟨fun p hp => by rwa [h₀, h₁], .refl hσ h₀ _, .refl hσ h₁ _⟩, fun x y hxy => by
    rwa [exteriorMap_of_id hσ h₀, exteriorMap_of_id hσ h₁]⟩

end Change

variable {R} {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {B : Type u} [CommRing B] [Algebra R B]
  {P₀ P₁ P₂ : Type u} [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] [AddCommGroup P₂]
  [Module B P₂] [Module R P₂] [IsScalarTower R B P₂] {JB : Ideal B}

/-- The isomorphism of the quotients is induced by the map of the modules. -/
abbrev IsInducedBy {K : Submodule B P₀} {L : Submodule A N₀} (π : P₀ →ₗ[R] N₀)
    (q : (P₀ ⧸ K) ≃ₗ[R] N₀ ⧸ L) : Prop :=
  ∀ v, q (K.mkQ v) = L.mkQ (π v)

/-- The map of determinants that an isomorphism of modules induces. -/
def determinantMap {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (q : M ≃ₗ[R] M') : determinant R M →ₗ[R] determinant R M' :=
  (ExteriorAlgebra.map q.toLinearMap).toLinearMap.restrict fun x hx v => by
    have h := congrArg (ExteriorAlgebra.map q.toLinearMap) (hx (q.symm v))
    rwa [map_mul, map_zero, ExteriorAlgebra.map_apply_ι, LinearEquiv.coe_coe,
      q.apply_symm_apply] at h

/-- The isomorphism `e` of the relative determinant of two lattices on a smaller disc with that of
two lattices on a larger one is the canonical one, induced by the restrictions `π₀` and `π₁`, as
`det(M ⊕ M') = det M ⊗ det M'` gives it when the second summand is common to both lattices: what
agrees still does when restricted, the preimage `K` of a lattice `L` contained in the lattices on
the smaller disc is one contained in those on the larger disc, with the same quotients, and `e ω` is
for `K` the same map of their determinants as `ω` is for `L`.  The linear maps `π₀` and `π₁` may be
any, and so may the rings and modules, as for `relativeDetLine`.

See more: zhu-intro-affine-grassmannians p.42
See more: zhu-intro-affine-grassmannians p.20
Convention: the isomorphism of the factorisation of determinant lines where the lattices agree on one of the factors, whose line is the ring; quotients by a lattice and by its preimage are then the same, and so are the maps of their determinants; for isomorphisms of lattices it is that of Lemma 1.5.6 (1). -/
def IsExtensionOf {ΓB : Submodule B (P₀ × P₁)} (π₀ : P₀ →ₗ[R] N₀) (π₁ : P₁ →ₗ[R] N₁)
    (e : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R JB ΓB) : Prop :=
  (∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ Γ) ∧ ∀ L : CommonLattice R J Γ, ∃ (K : CommonLattice R JB ΓB)
    (q₀ : (P₀ ⧸ K.left) ≃ₗ[R] N₀ ⧸ L.left) (q₁ : (P₁ ⧸ K.right) ≃ₗ[R] N₁ ⧸ L.right),
      (∀ p ∈ ΓB, p ∈ K.pairs ↔ (π₀ p.1, π₁ p.2) ∈ L.pairs) ∧ IsInducedBy π₀ q₀ ∧
        IsInducedBy π₁ q₁ ∧ ∀ ω, determinantMap q₁ ∘ₗ (e ω).1 K = ω.1 L ∘ₗ determinantMap q₀

/-- The isomorphism `γ` is the canonical isomorphism `det(Λ₀|Λ₁) ⊗ det(Λ₁|Λ₂) ≅ det(Λ₀|Λ₂)` of three
lattices: for a lattice `T` contained in all three it composes the maps
`det(Λ₀/T) → det(Λ₁/T) → det(Λ₂/T)`.  The rings and modules may be any, as for `relativeDetLine`;
without such a `T`, which lattices in one Tate space always have, no `γ` is canonical.  If any two
lattices contained in all three contain a third, there is exactly one such `γ`
(`LanglandsStatement.RelativeDet.existsUnique_isComposite`).

See more: zhu-intro-affine-grassmannians p.19
See more: zhu-intro-affine-grassmannians p.20 -/
def IsComposite {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)}
    {Γ₀₂ : Submodule B (P₀ × P₂)} (γ : relativeDetLine R JB Γ₀₁ ⊗[R] relativeDetLine R JB Γ₁₂ ≃ₗ[R]
      relativeDetLine R JB Γ₀₂) : Prop :=
  ∃ (T : Submodule B (P₀ × P₁ × P₂)) (L₀₁ : CommonLattice R JB Γ₀₁) (L₁₂ : CommonLattice R JB Γ₁₂)
    (L₀₂ : CommonLattice R JB Γ₀₂), L₀₁.pairs = T.map (LinearMap.id.prodMap (.fst B P₁ P₂)) ∧
      L₁₂.pairs = T.map (.snd B P₀ (P₁ × P₂)) ∧
      L₀₂.pairs = T.map (LinearMap.id.prodMap (.snd B P₁ P₂)) ∧
      ∀ ω ω' x y z, Carries ω.1 L₀₁ x y → Carries ω'.1 L₁₂ y z → Carries (γ (ω ⊗ₜ ω')).1 L₀₂ x z

end RelativeDet

end LanglandsStatement
