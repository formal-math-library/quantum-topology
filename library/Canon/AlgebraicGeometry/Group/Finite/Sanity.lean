import Canon.AlgebraicGeometry.Group.Finite
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Unramified.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Etale.Pi
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

noncomputable section

universe u

open CategoryTheory Limits MonObj WithConv TensorProduct

namespace FiniteCommGroupScheme

variable {k : Type u} [Field k]

/-- The trivial group scheme `Spec k`, represented by `k`.
Catalogue: ht-def-finite-group-scheme. -/
abbrev trivial (k : Type u) [Field k] : FiniteCommGroupScheme k := ⟨k⟩

/-- `µ_n = D(ℤ/n) = Spec k[ℤ/n]`, represented by the group algebra of `ℤ/n`.
Catalogue: ht-def-finite-group-scheme. -/
def muN (k : Type u) [Field k] (n : ℕ) [NeZero n] : FiniteCommGroupScheme k :=
  ⟨MonoidAlgebra k (Multiplicative (ZMod n))⟩

/-- A commutative finite group scheme has positive order: `0 < dim_k A(N)`.
Catalogue: ht-def-finite-group-scheme. -/
theorem finrank_pos (N : FiniteCommGroupScheme k) : 0 < Module.finrank k N.carrier := by
  have : Nontrivial N.carrier := (Bialgebra.algebraMap_injective (R := k) N.carrier).nontrivial
  exact Module.finrank_pos

/-- The group `N(R) = Alg_k(A(N), R)` of `R`-points of `N` is commutative.
Catalogue: ht-def-finite-group-scheme. -/
theorem points_mul_comm (N : FiniteCommGroupScheme k) (R : Type u) [CommRing R] [Algebra k R]
    (f g : WithConv (N.carrier →ₐ[k] R)) : f * g = g * f :=
  mul_comm f g

/-- `µ_n` is a commutative finite group scheme of order `n`.
Catalogue: ht-def-finite-group-scheme. -/
theorem finrank_muN (n : ℕ) [NeZero n] : Module.finrank k (muN k n).carrier = n := by
  show Module.finrank k (MonoidAlgebra k (Multiplicative (ZMod n))) = n
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod n)) k)]
  simp

/-- There is a commutative finite group scheme of order `2`, namely `µ₂ = Spec k[ℤ/2]`, built
here directly rather than through the helper `muN`.
Catalogue: ht-def-finite-group-scheme. -/
theorem exists_finrank_two : ∃ N : FiniteCommGroupScheme k, Module.finrank k N.carrier = 2 :=
  ⟨⟨MonoidAlgebra k (Multiplicative (ZMod 2))⟩, by
    show Module.finrank k (MonoidAlgebra k (Multiplicative (ZMod 2))) = 2
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) k)]
    simp⟩

/-- A local `k`-algebra has at most one `k`-point.
Catalogue: ht-con-connected-tale-decomposition-of-a-finite-group-scheme. -/
theorem algHom_eq_of_isLocalRing {A : Type u} [CommRing A] [Algebra k A] [IsLocalRing A]
    (f g : A →ₐ[k] k) : f = g := by
  have hker : ∀ h : A →ₐ[k] k, RingHom.ker h = IsLocalRing.maximalIdeal A := fun h =>
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective h
      fun c => ⟨algebraMap k A c, by simp⟩)
  ext a
  have h1 : a - algebraMap k A (f a) ∈ RingHom.ker f := by simp [RingHom.mem_ker]
  rw [hker f, ← hker g] at h1
  simp [RingHom.mem_ker, sub_eq_zero] at h1
  exact h1.symm

/-- The trivial group scheme is both étale and infinitesimal.
Catalogue: ht-con-connected-tale-decomposition-of-a-finite-group-scheme. -/
theorem trivial_isEtale_and_isInfinitesimal :
    (trivial k).IsEtale ∧ (trivial k).IsInfinitesimal :=
  ⟨(inferInstance : Algebra.Etale k k), (inferInstance : IsLocalRing k)⟩

/-- The infinitesimal part of a connected-étale decomposition has exactly one `k`-point.
Catalogue: ht-con-connected-tale-decomposition-of-a-finite-group-scheme. -/
theorem ConnectedEtaleDecomposition.subsingleton_points {N : FiniteCommGroupScheme k}
    (d : N.ConnectedEtaleDecomposition) : Subsingleton (d.infinitesimal.carrier →ₐ[k] k) :=
  have : IsLocalRing d.infinitesimal.carrier := d.isInfinitesimal
  ⟨algHom_eq_of_isLocalRing⟩

/-- The étale part of a connected-étale decomposition is reduced.
Catalogue: ht-con-connected-tale-decomposition-of-a-finite-group-scheme. -/
theorem ConnectedEtaleDecomposition.isReduced_etale {N : FiniteCommGroupScheme k}
    (d : N.ConnectedEtaleDecomposition) : IsReduced d.etale.carrier :=
  have : Algebra.Etale k d.etale.carrier := d.isEtale
  Algebra.FormallyUnramified.isReduced_of_field k _

/-- The order is multiplicative: `|N| = |N^et| · |N^inf|`.
Catalogue: ht-con-connected-tale-decomposition-of-a-finite-group-scheme. -/
theorem ConnectedEtaleDecomposition.finrank_eq {N : FiniteCommGroupScheme k}
    (d : N.ConnectedEtaleDecomposition) : Module.finrank k N.carrier =
      Module.finrank k d.etale.carrier * Module.finrank k d.infinitesimal.carrier :=
  d.equiv.toLinearEquiv.finrank_eq.trans Module.finrank_tensorProduct

/-- A Cartier dual has the same order: `|D(N)| = |N|`.
Catalogue: ht-con-cartier-duality-2. -/
theorem CartierDual.finrank_dual {N : FiniteCommGroupScheme k} (D : N.CartierDual) :
    Module.finrank k D.dual.carrier = Module.finrank k N.carrier :=
  D.pairing.finrank_eq.trans Subspace.dual_finrank_eq

/-- The trivial group scheme is its own Cartier dual, `⟨x, a⟩ = a x`.
Catalogue: ht-con-cartier-duality-2. -/
def trivialCartierDual : (trivial k).CartierDual where
  dual := trivial k
  pairing := (LinearMap.ringLmapEquivSelf k k k).symm
  pairing_mul x y := WithConv.ext <| LinearMap.ext_ring <| by
    simp [LinearMap.convMul_apply, CommSemiring.comul_apply, LinearMap.ringLmapEquivSelf_symm_apply]
  pairing_one := WithConv.ext <| LinearMap.ext_ring <| by
    simp [LinearMap.ringLmapEquivSelf_symm_apply, CommSemiring.counit_apply]
  dualDistrib_comul x := TensorProduct.ext' fun a b => by
    simp [TensorProduct.dualDistrib_apply, CommSemiring.comul_apply,
      LinearMap.ringLmapEquivSelf_symm_apply]
    ring
  counit_eq x := by simp [CommSemiring.counit_apply, LinearMap.ringLmapEquivSelf_symm_apply]
  pairing_antipode x := LinearMap.ext fun _ => rfl

/-- The Cartier-duality laws are consistent: the trivial group scheme has a Cartier dual.
Catalogue: ht-con-cartier-duality-2. -/
theorem trivial_cartierDual_nonempty : Nonempty (trivial k).CartierDual :=
  ⟨trivialCartierDual⟩

/-- The trivial group scheme lies in each of the four subcategories `N_uu, N_ul, N_lu, N_ll`.
Catalogue: ht-con-four-part-decomposition-n-n-uu-x-n-ul-x-n-lu-x-n-ll-of-a-fin. -/
theorem trivial_isOfType (e d : Bool) : (trivial k).IsOfType e d := by
  have h : ∀ b : Bool, cond b (trivial k).IsEtale (trivial k).IsInfinitesimal := fun b => by
    cases b
    · exact (inferInstance : IsLocalRing k)
    · exact (inferInstance : Algebra.Etale k k)
  exact ⟨h e, trivialCartierDual, h d⟩

/-- The parts `N_lu`, `N_ll` (first letter `l`) have exactly one `k`-point.
Catalogue: ht-con-four-part-decomposition-n-n-uu-x-n-ul-x-n-lu-x-n-ll-of-a-fin. -/
theorem FourPartDecomposition.subsingleton_points {N : FiniteCommGroupScheme k}
    (d : N.FourPartDecomposition) (e : Bool) :
    Subsingleton ((d.part false e).carrier →ₐ[k] k) :=
  have : IsLocalRing (d.part false e).carrier := (d.isOfType false e).1
  ⟨algHom_eq_of_isLocalRing⟩

/-- The parts `N_uu`, `N_ul` (first letter `u`) are reduced.
Catalogue: ht-con-four-part-decomposition-n-n-uu-x-n-ul-x-n-lu-x-n-ll-of-a-fin. -/
theorem FourPartDecomposition.isReduced_part_true {N : FiniteCommGroupScheme k}
    (d : N.FourPartDecomposition) (e : Bool) : IsReduced (d.part true e).carrier :=
  have : Algebra.Etale k (d.part true e).carrier := (d.isOfType true e).1
  Algebra.FormallyUnramified.isReduced_of_field k _

/-- The order is multiplicative over the four parts.
Catalogue: ht-con-four-part-decomposition-n-n-uu-x-n-ul-x-n-lu-x-n-ll-of-a-fin. -/
theorem FourPartDecomposition.finrank_eq {N : FiniteCommGroupScheme k}
    (d : N.FourPartDecomposition) : Module.finrank k N.carrier =
      (Module.finrank k (d.part true true).carrier * Module.finrank k (d.part true false).carrier) *
      (Module.finrank k (d.part false true).carrier *
        Module.finrank k (d.part false false).carrier) := by
  rw [d.equiv.toLinearEquiv.finrank_eq, Module.finrank_tensorProduct,
    Module.finrank_tensorProduct, Module.finrank_tensorProduct]

/-- `X[0] = X` for the finite group scheme `Spec A(N)` over `Spec k`.
Catalogue: ht-con-n-torsion-subgroup-scheme. -/
theorem isIso_torsion_zero_toGrp (N : FiniteCommGroupScheme k) :
    IsIso (Grp.torsion.ι (toGrp.obj N) 0) :=
  have key : ∀ f : toGrp.obj N ⟶ toGrp.obj N, f = 1 → IsIso (equalizer.ι f 1) := by
    rintro f rfl; exact equalizer.ι_of_self _
  key (Grp.mulBy (toGrp.obj N) 0) (zpow_zero _)

/-- The group scheme `toGrp.obj N` has underlying scheme `Spec A(N)`.
Catalogue: ht-def-finite-group-scheme. -/
theorem toGrp_obj_X_left (N : FiniteCommGroupScheme k) :
    (toGrp.obj N).X.left = AlgebraicGeometry.Spec (.of N.carrier) :=
  rfl

/-- `N ↦ Spec A(N)` is fully faithful, restricting Mathlib's `hopfSpec.fullyFaithful`.
Catalogue: ht-def-finite-group-scheme. -/
theorem toGrp_full_faithful : (toGrp (k := k)).Full ∧ (toGrp (k := k)).Faithful :=
  let h : (toGrp (k := k)).FullyFaithful :=
    (fullyFaithfulInducedFunctor _).comp AlgebraicGeometry.hopfSpec.fullyFaithful
  ⟨h.full, h.faithful⟩

/-- Morphisms of `N_k` act contravariantly on representing algebras: `(f ≫ g) a = f (g a)`.
Catalogue: ht-def-finite-group-scheme. -/
theorem comp_apply {N M P : FiniteCommGroupScheme k} (f : N ⟶ M) (g : M ⟶ P) (a : P.carrier) :
    (f ≫ g) a = f (g a) :=
  rfl

/-- Transposition: `⟨D(f) x, a⟩ = ⟨x, f a⟩`.
Catalogue: ht-con-cartier-duality-2. -/
theorem CartierDual.pairing_map {N M : FiniteCommGroupScheme k} (f : N ⟶ M) (DN : N.CartierDual)
    (DM : M.CartierDual) (x : DN.dual.carrier) (a : M.carrier) :
    DM.pairing (CartierDual.map f DN DM x) a = DN.pairing x (f a) := by
  simp [CartierDual.map, bialgHom, ofBialgHom]
  rfl

/-- A group-like element `x` of `A(D(N))` pairs to a character of `A(N)`: `⟨x, -⟩` is a
`k`-algebra map `A(N) → k` (by `⟨Δ x, a ⊗ b⟩ = ⟨x, a b⟩` and `ε x = ⟨x, 1⟩`).
Catalogue: ht-con-cartier-duality-2. -/
theorem CartierDual.exists_algHom_of_isGroupLikeElem {N : FiniteCommGroupScheme k}
    (D : N.CartierDual) {x : D.dual.carrier} (hx : IsGroupLikeElem k x) :
    ∃ χ : N.carrier →ₐ[k] k, χ.toLinearMap = D.pairing x := by
  refine ⟨AlgHom.ofLinearMap (D.pairing x) ((D.counit_eq x).symm.trans hx.counit_eq_one)
    fun a b => ?_, rfl⟩
  have h := LinearMap.congr_fun (D.dualDistrib_comul x) (a ⊗ₜ b)
  rw [hx.comul_eq_tmul_self] at h
  simpa [TensorProduct.dualDistrib_apply] using h.symm

end FiniteCommGroupScheme

namespace HopfAlgebra

/-- `[0] = η ∘ ε`, the trivial endomorphism.
Catalogue: ht-def-n-series-multiplication-by-n-map-of-a-group-scheme. -/
theorem mulBy_zero_apply (κ H : Type*) [CommSemiring κ] [CommSemiring H] [HopfAlgebra κ H]
    (x : H) : mulBy κ H 0 x = algebraMap κ H (Coalgebra.counit (R := κ) x) := by
  rw [mulBy, zpow_zero]; rfl

/-- `[1] = id`.
Catalogue: ht-def-n-series-multiplication-by-n-map-of-a-group-scheme. -/
theorem mulBy_one (κ H : Type*) [CommSemiring κ] [CommSemiring H] [HopfAlgebra κ H] :
    mulBy κ H 1 = AlgHom.id κ H := by
  rw [mulBy, zpow_one]

/-- On the group algebra `k[G]` (`Spec k[G]` the diagonalisable group `D(G)`), `[2] g = g²`.
Catalogue: ht-def-n-series-multiplication-by-n-map-of-a-group-scheme. -/
theorem mulBy_two_single (k : Type u) [Field k] {G : Type u} [CommGroup G] (g : G) :
    mulBy k (MonoidAlgebra k G) 2 (MonoidAlgebra.single g 1) = MonoidAlgebra.single (g ^ 2) 1 := by
  rw [mulBy, zpow_two, MonoidAlgebra.convMul_algHom_single_one]
  simp [sq]

/-- On the group algebra `k[G]`, `[-1] g = g⁻¹` (the antipode).
Catalogue: ht-def-n-series-multiplication-by-n-map-of-a-group-scheme. -/
theorem mulBy_neg_one_single (k : Type u) [Field k] {G : Type u} [CommGroup G] (g : G) :
    mulBy k (MonoidAlgebra k G) (-1) (MonoidAlgebra.single g 1) = MonoidAlgebra.single g⁻¹ 1 := by
  rw [mulBy, zpow_neg_one]
  show HopfAlgebra.antipode k (MonoidAlgebra.single g (1 : k)) = _
  rw [MonoidAlgebra.antipode_single]
  rfl

end HopfAlgebra

namespace CategoryTheory.Grp

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- `[1] = 𝟙 X` on a commutative group object.
Catalogue: ht-con-n-torsion-subgroup-scheme. -/
theorem mulBy_one (X : Grp C) [IsCommMonObj X.X] : mulBy X 1 = 𝟙 X := zpow_one _

/-- `[2]` is `x ↦ x · x` in the group law: the diagonal followed by the multiplication `μ`.
Catalogue: ht-con-n-torsion-subgroup-scheme. -/
theorem mulBy_two_hom_hom (X : Grp C) [IsCommMonObj X.X] :
    (mulBy X 2).hom.hom = CartesianMonoidalCategory.lift (𝟙 X.X) (𝟙 X.X) ≫ μ[X.X] := by
  simp only [mulBy, zpow_two, Hom.mul_def]
  rfl

/-- `[-1]` is the inversion `ι` of the group law.
Catalogue: ht-con-n-torsion-subgroup-scheme. -/
theorem mulBy_neg_one_hom_hom (X : Grp C) [IsCommMonObj X.X] :
    (mulBy X (-1)).hom.hom = ι[X.X] := by
  simp only [mulBy, zpow_neg_one, Hom.hom_hom_inv, GrpObj.inv_eq_inv]
  rfl

variable [HasEqualizers C]

/-- The inclusion `X[n] → X` followed by `[n]` is trivial.
Catalogue: ht-con-n-torsion-subgroup-scheme. -/
theorem torsion_ι_comp_mulBy (X : Grp C) [IsCommMonObj X.X] (n : ℤ) :
    torsion.ι X n ≫ mulBy X n = 1 := by
  refine (equalizer.condition (mulBy X n) 1).trans ?_
  simp only [Hom.one_def, SemiCartesianMonoidalCategory.comp_toUnit_assoc]
  rfl

/-- `X[0] = X`: the inclusion `X[0] → X` is an isomorphism.
Catalogue: ht-con-n-torsion-subgroup-scheme. -/
theorem isIso_torsion_zero (X : Grp C) [IsCommMonObj X.X] : IsIso (torsion.ι X 0) :=
  have key : ∀ f : X ⟶ X, f = 1 → IsIso (equalizer.ι f 1) := by
    rintro f rfl; exact equalizer.ι_of_self _
  key (mulBy X 0) (zpow_zero _)

/-- `X[1]` is trivial: the inclusion `X[1] → X` is the trivial map.
Catalogue: ht-con-n-torsion-subgroup-scheme. -/
theorem torsion_one_ι_eq_one (X : Grp C) [IsCommMonObj X.X] : torsion.ι X 1 = 1 := by
  have h := torsion_ι_comp_mulBy X 1
  rwa [mulBy_one, Category.comp_id] at h

end CategoryTheory.Grp

namespace FiniteCommGroupScheme

open MonoidAlgebra

variable {k : Type u} [Field k]

/-- The sign character `a ↦ (-1)^a` of `ℤ/2`. -/
def sgn (k : Type u) [Field k] : AddChar (ZMod 2) k := AddChar.zmodChar 2 (ζ := (-1 : k)) (by simp)

/-- The character `χ_g : h ↦ (-1)^{gh}` of `ℤ/2`. -/
def chi (k : Type u) [Field k] (g : Multiplicative (ZMod 2)) : Multiplicative (ZMod 2) →* k :=
  ((sgn k).compAddMonoidHom (AddMonoidHom.mulLeft g.toAdd)).toMonoidHom

theorem chi_apply (g h : Multiplicative (ZMod 2)) : chi k g h = sgn k (g.toAdd * h.toAdd) := rfl

theorem chi_mul (g g' h : Multiplicative (ZMod 2)) : chi k (g * g') h = chi k g h * chi k g' h := by
  simp only [chi_apply, toAdd_mul, add_mul, AddChar.map_add_eq_mul]

theorem chi_comm (g h : Multiplicative (ZMod 2)) : chi k g h = chi k h g := by
  simp only [chi_apply, _root_.mul_comm]

theorem chi_inv (g h : Multiplicative (ZMod 2)) : chi k g⁻¹ h = chi k g h⁻¹ := by
  simp only [chi_apply, toAdd_inv, neg_mul, mul_neg]

/-- The representing algebra `k[ℤ/2]` of `µ₂`. -/
abbrev H2 (k : Type u) [Field k] := MonoidAlgebra k (Multiplicative (ZMod 2))

/-- Evaluation at the character `χ_g`, a `k`-point of `Spec k[ℤ/2]`. -/
def ev (g : Multiplicative (ZMod 2)) : H2 k →ₐ[k] k := MonoidAlgebra.lift k k _ (chi k g)

theorem ev_single (g h : Multiplicative (ZMod 2)) (c : k) :
    ev g (single h c) = c * chi k g h := by
  simp [ev, lift_single]

/-- The characters as elements of the convolution algebra `A(N)*`. -/
def evConv (k : Type u) [Field k] :
    Multiplicative (ZMod 2) →* WithConv (H2 k →ₗ[k] k) where
  toFun g := toConv (ev g).toLinearMap
  map_one' := by
    ext h
    simp [ev_single, chi_apply]
  map_mul' g g' := by
    ext h
    simp [ev_single, chi_mul]

/-- The sign pairing `k[ℤ/2] → k[ℤ/2]*` as an algebra map to the convolution algebra. -/
def pairAlg (k : Type u) [Field k] : H2 k →ₐ[k] WithConv (H2 k →ₗ[k] k) :=
  MonoidAlgebra.lift k _ _ (evConv k)

theorem pairAlg_single (g : Multiplicative (ZMod 2)) (c : k) :
    pairAlg k (single g c) = c • toConv (ev g).toLinearMap := by
  simp [pairAlg, lift_single, evConv]

theorem sgn_one : sgn k 1 = -1 := by
  have : ZMod.val (1 : ZMod 2) = 1 := rfl
  rw [sgn, AddChar.zmodChar_apply, this, pow_one]

/-- The nontrivial element `σ` of `ℤ/2`. -/
abbrev sigma : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The character table `k[ℤ/2] → k^{ℤ/2}`, `x ↦ (χ_h(x))_h`. -/
def table (k : Type u) [Field k] : H2 k →ₐ[k] (Multiplicative (ZMod 2) → k) :=
  AlgHom.pi fun h => ev h

/-- The coordinate `v ↦ v_h` of `k^{ℤ/2}`. -/
def coord (k : Type u) [Field k] (h : Multiplicative (ZMod 2)) :
    (Multiplicative (ZMod 2) → k) →ₗ[k] k :=
  LinearMap.proj h

/-- The inverse of the character table, `v ↦ ½ ((v₁ + v_σ) · 1 + (v₁ - v_σ) · σ)`. -/
def untable (k : Type u) [Field k] : (Multiplicative (ZMod 2) → k) →ₗ[k] H2 k :=
  (2 : k)⁻¹ • (lsingle 1 ∘ₗ (coord k 1 + coord k sigma) +
    lsingle sigma ∘ₗ (coord k 1 - coord k sigma))

theorem table_single (g : Multiplicative (ZMod 2)) :
    table k (single g 1) = fun h => chi k h g := by
  ext h
  simp [table, ev_single]

theorem untable_apply (v : Multiplicative (ZMod 2) → k) : untable k v =
    single 1 ((2 : k)⁻¹ * (v 1 + v sigma)) + single sigma ((2 : k)⁻¹ * (v 1 - v sigma)) := by
  simp [untable, coord, smul_add, smul_sub, smul_single, smul_eq_mul, mul_add, mul_sub,
    single_add, single_sub]

theorem untable_table (h2 : (2 : k) ≠ 0) (x : H2 k) : untable k (table k x) = x := by
  suffices H : untable k ∘ₗ (table k).toLinearMap = LinearMap.id from congr($H x)
  ext g : 2
  suffices H : ∀ a : ZMod 2, untable k (table k (single (Multiplicative.ofAdd a) 1)) =
      single (Multiplicative.ofAdd a) 1 from H g.toAdd
  intro a
  rw [table_single, untable_apply]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · simp only [chi_apply, toAdd_ofAdd, toAdd_one, mul_zero, AddChar.map_zero_eq_one,
      one_add_one_eq_two, inv_mul_cancel₀ h2, sub_self, mul_zero, single_zero, add_zero]
    rfl
  · simp only [chi_apply, toAdd_ofAdd, toAdd_one, AddChar.map_zero_eq_one, sgn_one,
      _root_.mul_one]
    rw [add_neg_cancel, sub_neg_eq_add, one_add_one_eq_two, inv_mul_cancel₀ h2, mul_zero,
      single_zero, zero_add]

theorem table_injective (h2 : (2 : k) ≠ 0) : Function.Injective (table k) :=
  Function.LeftInverse.injective (untable_table h2)

theorem finrank_H2 : Module.finrank k (H2 k) = 2 :=
  finrank_muN (k := k) 2

theorem table_bijective (h2 : (2 : k) ≠ 0) : Function.Bijective (table k) := by
  refine ⟨table_injective h2, ?_⟩
  have hdim : Module.finrank k (H2 k) = Module.finrank k (Multiplicative (ZMod 2) → k) := by
    rw [finrank_H2, Module.finrank_fintype_fun_eq_card]
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (table k).toLinearMap)).mp (table_injective h2)

/-- The character table as an algebra isomorphism `k[ℤ/2] ≅ k × k`. -/
def tableEquiv (h2 : (2 : k) ≠ 0) : H2 k ≃ₐ[k] (Multiplicative (ZMod 2) → k) :=
  AlgEquiv.ofBijective (table k) (table_bijective h2)

/-- `k[ℤ/2]` is an étale `k`-algebra when `2 ≠ 0` in `k`. -/
theorem etale_H2 (h2 : (2 : k) ≠ 0) : Algebra.Etale k (H2 k) :=
  Algebra.Etale.of_equiv (tableEquiv h2).symm

/-- The sign pairing `k[ℤ/2] → k[ℤ/2]*`, `⟨g, h⟩ = (-1)^{gh}`. -/
def pairLin (k : Type u) [Field k] : H2 k →ₗ[k] Module.Dual k (H2 k) :=
  (WithConv.linearEquiv k _).toLinearMap ∘ₗ (pairAlg k).toLinearMap

theorem pairLin_single (g : Multiplicative (ZMod 2)) (c : k) :
    pairLin k (single g c) = c • (ev g).toLinearMap := by
  simp [pairLin, pairAlg_single]

theorem pairLin_apply_single (x : H2 k) (h : Multiplicative (ZMod 2)) :
    pairLin k x (single h 1) = table k x h := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  | single g c => simp [pairLin_single, table, ev_single, chi_comm]

theorem pairLin_injective (h2 : (2 : k) ≠ 0) : Function.Injective (pairLin k) := fun x y hxy =>
  table_injective h2 (funext fun h => by rw [← pairLin_apply_single, ← pairLin_apply_single, hxy])

theorem pairLin_mul (x y : H2 k) :
    toConv (pairLin k (x * y)) = toConv (pairLin k x) * toConv (pairLin k y) := by
  simp [pairLin]

theorem pairLin_one : toConv (pairLin k 1) = 1 := by
  simp [pairLin]

theorem pairLin_comul (x : H2 k) : dualDistrib k (H2 k) (H2 k)
    (map (pairLin k) (pairLin k) (Coalgebra.comul (R := k) x)) =
      pairLin k x ∘ₗ LinearMap.mul' k (H2 k) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    refine TensorProduct.ext' fun a b => ?_
    simp [pairLin_single, TensorProduct.dualDistrib_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_comp, hx, hy]
  | smul c x hx => simp only [map_smul, LinearMap.smul_comp, hx]

theorem pairLin_counit (x : H2 k) : Coalgebra.counit (R := k) x = pairLin k x 1 := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp [pairLin_single]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x hx => simp only [map_smul, LinearMap.smul_apply, hx]

theorem pairLin_antipode (x : H2 k) :
    pairLin k (HopfAlgebra.antipode k x) = pairLin k x ∘ₗ HopfAlgebra.antipode k := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    ext h
    simp [pairLin_single, ev_single, antipode_single, chi_inv]
  | add x y hx hy => simp only [map_add, LinearMap.add_comp, hx, hy]
  | smul c x hx => simp only [map_smul, LinearMap.smul_comp, hx]

/-- `µ₂ = Spec k[ℤ/2]`. -/
abbrev muTwo (k : Type u) [Field k] : FiniteCommGroupScheme k := muN k 2

/-- The Cartier self-duality `D(µ₂) ≅ µ₂` of `µ₂` over a field with `2 ≠ 0`, by the sign
pairing `⟨g, h⟩ = (-1)^{gh}` (the Cartier dual of `µ₂` is `ℤ/2`, and `ℤ/2 ≅ µ₂` as `-1 ≠ 1`). -/
def cartierDualMuTwo (h2 : (2 : k) ≠ 0) : (muTwo k).CartierDual where
  dual := muTwo k
  pairing := LinearMap.linearEquivOfInjective (pairLin k) (pairLin_injective h2)
    Subspace.dual_finrank_eq.symm
  pairing_mul := pairLin_mul
  pairing_one := pairLin_one
  dualDistrib_comul := pairLin_comul
  counit_eq := pairLin_counit
  pairing_antipode := pairLin_antipode

section MuP

variable (p : ℕ) [Fact p.Prime]

/-- The representing algebra `𝔽_p[ℤ/p]` of `µ_p` over `𝔽_p`. -/
abbrev Hp := MonoidAlgebra (ZMod p) (Multiplicative (ZMod p))

theorem pow_char_Hp (x : Hp p) : x ^ p = algebraMap (ZMod p) (Hp p) (Coalgebra.counit x) := by
  have : CharP (Hp p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (Hp p)).injective p
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | add x y hx hy => rw [add_pow_char, hx, hy, map_add, map_add]
  | single g c =>
    have hg : g ^ p = 1 := by
      rw [← ofAdd_toAdd (g ^ p), toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
    rw [single_pow, hg, ZMod.pow_card]
    simp [CommSemiring.counit_apply]

/-- `𝔽_p[ℤ/p]` is local: `x^p = ε(x)`, so `x` is a unit when `ε(x) ≠ 0` and nilpotent otherwise. -/
theorem isLocalRing_Hp : IsLocalRing (Hp p) := by
  have hp := (Fact.out : p.Prime).ne_zero
  have unit_of : ∀ x : Hp p, Coalgebra.counit (R := ZMod p) x ≠ 0 → IsUnit x := fun x hx =>
    (isUnit_pow_iff hp).mp (pow_char_Hp p x ▸ (Ne.isUnit hx).map _)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases hx : Coalgebra.counit (R := ZMod p) x = 0
  · right
    refine unit_of _ ?_
    rw [map_sub, hx, sub_zero]
    simp
  · exact .inl (unit_of x hx)

end MuP

section Pad

variable (A : Type u) [CommRing A] [Bialgebra k A]

/-- `A → (A ⊗ k) ⊗ (k ⊗ k)`, `x ↦ (x ⊗ 1) ⊗ (1 ⊗ 1)`. -/
def padTo : A →ₐc[k] (A ⊗[k] k) ⊗[k] (k ⊗[k] k) :=
  (Bialgebra.TensorProduct.map (Bialgebra.TensorProduct.rid k k A).symm.toBialgHom
    (Bialgebra.TensorProduct.lid k k).symm.toBialgHom).comp
      (Bialgebra.TensorProduct.rid k k A).symm.toBialgHom

/-- `(A ⊗ k) ⊗ (k ⊗ k) → A`, `(x ⊗ a) ⊗ (b ⊗ c) ↦ a b c x`. -/
def padFrom : (A ⊗[k] k) ⊗[k] (k ⊗[k] k) →ₐc[k] A :=
  (Bialgebra.TensorProduct.rid k k A).toBialgHom.comp
    (Bialgebra.TensorProduct.map (Bialgebra.TensorProduct.rid k k A).toBialgHom
      (Bialgebra.TensorProduct.lid k k).toBialgHom)

variable {A}

theorem padTo_apply (x : A) :
    padTo (k := k) A x = (x ⊗ₜ[k] (1 : k)) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k)) := by
  simp [padTo, Bialgebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.rid_symm_apply,
    Bialgebra.TensorProduct.lid_symm_apply]

theorem padFrom_tmul (x : A) (a b c : k) :
    padFrom (k := k) A ((x ⊗ₜ[k] a) ⊗ₜ[k] (b ⊗ₜ[k] c)) = (a * (b * c)) • x := by
  simp [padFrom, Bialgebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.rid_tmul,
    Bialgebra.TensorProduct.lid_tmul, smul_smul, _root_.mul_comm]

theorem pad_tmul (x : A) (a b c : k) : (x ⊗ₜ[k] a) ⊗ₜ[k] (b ⊗ₜ[k] c) =
    (a * (b * c)) • ((x ⊗ₜ[k] (1 : k)) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k))) := by
  have ha : x ⊗ₜ[k] a = a • (x ⊗ₜ[k] (1 : k)) := by
    rw [← TensorProduct.tmul_smul, smul_eq_mul, _root_.mul_one]
  have hbc : b ⊗ₜ[k] c = (b * c) • ((1 : k) ⊗ₜ[k] (1 : k)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one, _root_.mul_comm, ← smul_eq_mul c b,
      TensorProduct.smul_tmul, smul_eq_mul, _root_.mul_one]
  rw [ha, hbc, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, _root_.mul_comm]
  exact (TensorProduct.smul_tmul' _ _ _).symm

theorem padTo_padFrom (t : (A ⊗[k] k) ⊗[k] (k ⊗[k] k)) :
    padTo (k := k) A (padFrom (k := k) A t) = t := by
  have L : (padTo (k := k) A).toLinearMap ∘ₗ (padFrom (k := k) A).toLinearMap = LinearMap.id :=
    TensorProduct.ext_fourfold' fun x a b c => by
      change padTo (k := k) A (padFrom (k := k) A _) = _
      rw [padFrom_tmul, map_smul, padTo_apply, pad_tmul x a b c]
      rfl
  exact congr($L t)

variable (A) in
/-- The unit isomorphism `A ≅ (A ⊗ k) ⊗ (k ⊗ k)` of bialgebras. -/
def padEquiv : A ≃ₐc[k] (A ⊗[k] k) ⊗[k] (k ⊗[k] k) :=
  BialgEquiv.ofBialgHom (padTo (k := k) A) (padFrom (k := k) A)
    (BialgHom.ext fun t => padTo_padFrom t)
    (BialgHom.ext fun x => by
      rw [BialgHom.comp_apply, padTo_apply, padFrom_tmul]
      simp)

end Pad

section F3

theorem two_ne_zero_F3 : (2 : ZMod 3) ≠ 0 := by decide

/-- `µ₂ = Spec 𝔽₃[ℤ/2]` over `𝔽₃`, a commutative finite group scheme of order `2`: étale, with
étale Cartier dual (`µ₂ ≅ ℤ/2` as `-1 ∈ 𝔽₃`).
Catalogue: ht-def-finite-group-scheme. -/
def muTwoF3 : FiniteCommGroupScheme (ZMod 3) := muN (ZMod 3) 2

/-- `µ₃ = Spec 𝔽₃[ℤ/3]` over `𝔽₃`, the infinitesimal (connected) group scheme of order `3`.
Catalogue: ht-def-finite-group-scheme. -/
def muThreeF3 : FiniteCommGroupScheme (ZMod 3) := muN (ZMod 3) 3

/-- `µ₆ = µ₂ × µ₃ = Spec (𝔽₃[ℤ/2] ⊗ 𝔽₃[ℤ/3])` over `𝔽₃`, of order `6`.
Catalogue: ht-def-finite-group-scheme. -/
def muSixF3 : FiniteCommGroupScheme (ZMod 3) :=
  ⟨(muN (ZMod 3) 2).carrier ⊗[ZMod 3] (muN (ZMod 3) 3).carrier⟩

theorem muTwoF3_isEtale : muTwoF3.IsEtale := etale_H2 two_ne_zero_F3

theorem muThreeF3_isInfinitesimal : muThreeF3.IsInfinitesimal := isLocalRing_Hp 3

/-- The Cartier self-duality `D(µ₂) ≅ µ₂` over `𝔽₃`, by the sign pairing `⟨g, h⟩ = (-1)^{gh}`.
Catalogue: ht-con-cartier-duality-2. -/
def cartierDualMuTwoF3 : muTwoF3.CartierDual := cartierDualMuTwo two_ne_zero_F3

/-- The connected-étale decomposition `µ₆ ≅ µ₂ × µ₃` over `𝔽₃`: étale part `µ₂`, infinitesimal
part `µ₃` (both non-trivial).
Catalogue: ht-con-connected-tale-decomposition-of-a-finite-group-scheme. -/
def connEtaleMuSixF3 : muSixF3.ConnectedEtaleDecomposition where
  etale := muTwoF3
  infinitesimal := muThreeF3
  isEtale := muTwoF3_isEtale
  isInfinitesimal := muThreeF3_isInfinitesimal
  equiv := BialgEquiv.refl (ZMod 3) _

/-- `µ₂` over `𝔽₃` is of type `uu`: étale with an étale Cartier dual. -/
theorem muTwoF3_isOfType : muTwoF3.IsOfType true true :=
  ⟨muTwoF3_isEtale, cartierDualMuTwoF3, muTwoF3_isEtale⟩

/-- The four-part decomposition of `µ₂` over `𝔽₃` (order prime to `3`): `N_uu = µ₂`, and the
parts `N_ul, N_lu, N_ll` are trivial, as for every `N` of order prime to `p`; `N_uu` carries the
non-trivial Cartier self-duality `cartierDualMuTwoF3`.
Catalogue: ht-con-four-part-decomposition-n-n-uu-x-n-ul-x-n-lu-x-n-ll-of-a-fin. -/
def fourPartMuTwoF3 : muTwoF3.FourPartDecomposition where
  part e d := cond (e && d) muTwoF3 (trivial (ZMod 3))
  isOfType e d := by
    cases e <;> cases d
    · exact trivial_isOfType false false
    · exact trivial_isOfType false true
    · exact trivial_isOfType true false
    · exact muTwoF3_isOfType
  equiv := padEquiv (muN (ZMod 3) 2).carrier

open MonoidAlgebra in
/-- The coefficient of `1` in `k[G]`, an idempotent of the convolution algebra `k[G]*`
(the indicator of the unit of `G`).
Catalogue: ht-con-cartier-duality-2. -/
def coeffOne (k : Type u) [Field k] (G : Type u) [Group G] : Module.Dual k (MonoidAlgebra k G) :=
  Finsupp.lapply 1 ∘ₗ (coeffLinearEquiv k).toLinearMap

/-- `e(g) = [g = 1]`.
Catalogue: ht-con-cartier-duality-2. -/
theorem coeffOne_single (G : Type u) [Group G] [DecidableEq G] (g : G) (c : k) :
    coeffOne k G (single g c) = if g = 1 then c else 0 := by
  simp [coeffOne, Finsupp.single_apply]

/-- `e * e = e` in the convolution algebra `k[G]*`.
Catalogue: ht-con-cartier-duality-2. -/
theorem coeffOne_mul_self (G : Type u) [Group G] :
    toConv (coeffOne k G) * toConv (coeffOne k G) = toConv (coeffOne k G) := by
  classical
  refine WithConv.ext <| MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp [LinearMap.convMul_apply, coeffOne_single, lsingle_apply]

/-- Every Cartier dual of `µ₃` over `𝔽₃` is non-local (`A(µ₃)*` has the non-trivial idempotent
`[g = 1]`), while `µ₃` is local: `D(N)` is not `N`.
Catalogue: ht-con-cartier-duality-2. -/
theorem muThreeF3_cartierDual_not_isInfinitesimal (D : muThreeF3.CartierDual) :
    ¬ D.dual.IsInfinitesimal := by
  intro hD
  have : IsLocalRing D.dual.carrier := hD
  obtain ⟨x, hx⟩ : ∃ x, D.pairing x = coeffOne (ZMod 3) (Multiplicative (ZMod 3)) :=
    ⟨_, D.pairing.apply_symm_apply _⟩
  have hxx : x * x = x := D.pairing.injective <| toConv_injective <| by
    rw [D.pairing_mul, hx]; exact coeffOne_mul_self _
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with hu | hu
  ·
    obtain ⟨y, hy⟩ := hu.exists_left_inv
    have h1 : x = 1 := by
      calc x = y * (x * x) := by rw [← _root_.mul_assoc, hy, _root_.one_mul]
        _ = 1 := by rw [hxx, hy]
    have hp1 := congrArg (fun φ => φ.ofConv (single (Multiplicative.ofAdd (1 : ZMod 3))
      (1 : ZMod 3))) D.pairing_one
    have h := hp1.symm.trans (congrArg (fun t => D.pairing t _) h1.symm) |>.trans
      (congrArg (fun φ => φ (single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ZMod 3))) hx)
        |>.trans (coeffOne_single _ _ _)
    revert h
    simp only [LinearMap.convOne_def, ofConv_toConv]
    change Coalgebra.counit (R := ZMod 3) (single (M := Multiplicative (ZMod 3))
      (.ofAdd 1) (1 : ZMod 3)) = _ → False
    simp
  ·
    obtain ⟨y, hy⟩ := hu.exists_left_inv
    have h0 : x = 0 := by
      calc x = y * ((1 - x) * x) := by rw [← _root_.mul_assoc, hy, _root_.one_mul]
        _ = 0 := by rw [sub_mul, _root_.one_mul, hxx, sub_self, mul_zero]
    have h := (congrArg (fun t => D.pairing t (single 1 1)) h0.symm).trans
      (congrArg (fun φ => φ (single (1 : Multiplicative (ZMod 3)) (1 : ZMod 3))) hx)
        |>.trans (coeffOne_single _ _ _)
    simp only [map_zero, if_pos] at h
    exact zero_ne_one (α := ZMod 3) h

/-- `µ₃` over `𝔽₃` is not of type `ll`: it is infinitesimal, but no Cartier dual of it is.
Catalogue: ht-con-four-part-decomposition-n-n-uu-x-n-ul-x-n-lu-x-n-ll-of-a-fin. -/
theorem muThreeF3_not_isOfType_false_false : ¬ muThreeF3.IsOfType false false :=
  fun ⟨_, D, hD⟩ => muThreeF3_cartierDual_not_isInfinitesimal D hD

end F3

end FiniteCommGroupScheme

