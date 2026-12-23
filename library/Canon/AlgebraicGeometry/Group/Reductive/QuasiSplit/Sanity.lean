import Canon.AlgebraicGeometry.Group.Reductive.QuasiSplit
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.Sanity
import Canon.RingTheory.FormalGroup.CartierDuality
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.NormNum

universe u

open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra

noncomputable section

namespace AlgebraicGroup.Sanity

/-- The multiplicative group `𝔾_m` over `ℝ`, `A ↦ Aˣ`. -/
def gm : CommAlgCat.{0} ℝ ⥤ GrpCat.{0} where
  obj A := GrpCat.of Aˣ
  map f := GrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inversion on `𝔾_m(A) = Aˣ`. -/
def invEquiv (A : CommAlgCat.{0} ℝ) : gm.obj A ≃* gm.obj A where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := mul_inv (α := (A : Type)ˣ) x y

/-- Inversion `z ↦ z⁻¹`, the non-trivial pinned automorphism of `𝔾_m`. -/
def invAut : Aut gm :=
  NatIso.ofComponents (fun A => (invEquiv A).toGrpIso)
    fun f => GrpCat.hom_ext (MonoidHom.ext fun x => (map_inv (gm.map f).hom x).symm)

/-- Inversion is an involution. -/
theorem invAut_mul_self : invAut * invAut = 1 :=
  Iso.ext (NatTrans.ext (funext fun _ => GrpCat.hom_ext (MonoidHom.ext fun x => inv_inv x)))

/-- `Gal(ℂ/ℝ) = {1, conj}`. -/
theorem galois_cases (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · exact Or.inl (AlgEquiv.ext fun x => DFunLike.congr_fun h x)
  · exact Or.inr (AlgEquiv.ext fun x => DFunLike.congr_fun h x)

/-- Complex conjugation is not the identity. -/
theorem conjAe_ne_one : Complex.conjAe ≠ 1 := fun h => by
  have := DFunLike.congr_fun h Complex.I
  simp [Complex.ext_iff] at this
  norm_num at this

/-- Complex conjugation is an involution. -/
theorem conjAe_mul_self : Complex.conjAe * Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) :=
  AlgEquiv.ext fun x => by simp

open scoped Classical in
/-- The `Aut 𝔾_m`-torsor of `ℂ/ℝ`, conjugation acting by inversion. -/
def theta : (ℂ ≃ₐ[ℝ] ℂ) →* Aut gm where
  toFun σ := if σ = Complex.conjAe then invAut else 1
  map_one' := if_neg conjAe_ne_one.symm
  map_mul' σ τ := by
    rcases galois_cases σ with rfl | rfl <;> rcases galois_cases τ with rfl | rfl <;>
      simp [conjAe_mul_self, invAut_mul_self, conjAe_ne_one.symm]

/-- `theta conj = inversion`. -/
theorem theta_conj : theta Complex.conjAe = invAut := if_pos rfl

/-- The unit `i ⊗ 1 ∈ (ℂ ⊗_ℝ ℝ)ˣ`. -/
def iUnit : (ℂ ⊗[ℝ] ℝ)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft (R := ℝ) (S := ℝ) (A := ℂ) (B := ℝ) : ℂ →* _)
    (Units.mk0 Complex.I Complex.I_ne_zero)

/-- The unit `2 ⊗ 1 ∈ (ℂ ⊗_ℝ ℝ)ˣ`. -/
def twoUnit : (ℂ ⊗[ℝ] ℝ)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft (R := ℝ) (S := ℝ) (A := ℂ) (B := ℝ) : ℂ →* _)
    (Units.mk0 2 two_ne_zero)

/-- Test (`U(1)(ℝ)` is the unit circle): `i`, of norm one, is an `ℝ`-point of the twist of `𝔾_m`
by `ℂ/ℝ` through inversion (the twist through which `quasiSplitFormPoints` is defined).
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
theorem iUnit_mem :
    iUnit ∈ galoisTwistFormPoints ℂ theta (MonoidHom.id _) (CommAlgCat.of ℝ ℝ) := by
  refine Subgroup.mem_iInf.mpr fun σ => ?_
  show ((MonoidHom.id (Aut gm) (theta σ)).hom.app _).hom
    ((gm.map (CommAlgCat.ofHom σ.toAlgHom ▷ CommAlgCat.of ℝ ℝ)).hom iUnit) = iUnit
  rcases galois_cases σ with rfl | rfl
  · simp only [map_one]
    apply Units.ext
    show Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℝ) (Complex.I ⊗ₜ[ℝ] (1 : ℝ)) =
      Complex.I ⊗ₜ[ℝ] (1 : ℝ)
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  · simp only [MonoidHom.id_apply, theta_conj]
    apply Units.ext
    show Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ ℝ)
      (Complex.I⁻¹ ⊗ₜ[ℝ] (1 : ℝ)) = Complex.I ⊗ₜ[ℝ] (1 : ℝ)
    rw [Algebra.TensorProduct.map_tmul]
    congr 1
    simp [Complex.inv_I]

/-- Test (`U(1)(ℝ)` is the unit circle): `2`, of norm `4`, is not an `ℝ`-point of the twist
(it is a point of the split form `𝔾_m`).
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
theorem twoUnit_not_mem :
    twoUnit ∉ galoisTwistFormPoints ℂ theta (MonoidHom.id _) (CommAlgCat.of ℝ ℝ) := by
  intro h
  have h₀ : ((MonoidHom.id (Aut gm) (theta Complex.conjAe)).hom.app _).hom
      ((gm.map (CommAlgCat.ofHom Complex.conjAe.toAlgHom ▷ CommAlgCat.of ℝ ℝ)).hom twoUnit) =
        twoUnit :=
    Subgroup.mem_iInf.mp h Complex.conjAe
  rw [MonoidHom.id_apply, theta_conj] at h₀
  have h' := congrArg Units.val h₀
  change Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ ℝ)
    ((2 : ℂ)⁻¹ ⊗ₜ[ℝ] (1 : ℝ)) = (2 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) at h'
  rw [Algebra.TensorProduct.map_tmul] at h'
  have h2 := congrArg (Algebra.TensorProduct.rid ℝ ℝ ℂ) h'
  simp only [Algebra.TensorProduct.rid_tmul, one_smul, map_inv₀, map_ofNat] at h2
  norm_num at h2

/-- Test (`U(1)(ℝ)` is the unit circle): no `ℝ`-point of the twisted group functor `G^ρ` is
`2`. Fails if `galoisTwistForm` were the untwisted base change `R ↦ G(ℂ ⊗ R)`.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
theorem galoisTwistForm_val_ne_twoUnit
    (x : (galoisTwistForm ℂ theta (MonoidHom.id _)).obj (CommAlgCat.of ℝ ℝ)) :
    x.1 ≠ twoUnit := by
  obtain ⟨y, hy⟩ := x
  rintro (rfl : y = twoUnit)
  exact twoUnit_not_mem hy

section Pinned

variable {F : Type u} [Field F] {Out : Type*} [Group Out] {H : Type u} [CommRing H]
  [HopfAlgebra F H] {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.Finite ℤ X] [Module.Finite ℤ Y] {G : SplitReductiveGroup F H ι X Y}

/-- Degenerate case (`E = F`): `Gal(F/F)` is trivial, so every point of `G(F ⊗ R)` is a point of
the quasi-split form, whatever `ρ` and `act`.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
theorem quasiSplitFormPoints_self (p : G.Pinning) (ρ : (F ≃ₐ[F] F) →* Out)
    (act : Out →* p.pinnedAut) (R : CommAlgCat.{u} F) : quasiSplitFormPoints F p ρ act R = ⊤ := by
  refine eq_top_iff.mpr fun g _ => Subgroup.mem_iInf.mpr fun σ => ?_
  obtain rfl : σ = 1 := AlgEquiv.ext fun x => σ.commutes x
  have h1 : CommAlgCat.ofHom (1 : F ≃ₐ[F] F).toAlgHom = 𝟙 (CommAlgCat.of F F) := rfl
  show ((convPointsFunctor F H).map (CommAlgCat.ofHom (1 : F ≃ₐ[F] F).toAlgHom ▷ R) ≫
    ((p.pinnedAut.subtype.comp act) (ρ 1)).hom.app _).hom g = g
  have h2 : (p.pinnedAut.subtype.comp act) (ρ 1) = 1 := by rw [map_one, map_one]
  rw [h1, id_whiskerRight, CategoryTheory.Functor.map_id, Category.id_comp, h2]
  rfl

/-- For `E = F` the quasi-split form is the split group `R ↦ G(F ⊗ R)`. -/
def isoQuasiSplitFormSelf (p : G.Pinning) (ρ : (F ≃ₐ[F] F) →* Out) (act : Out →* p.pinnedAut) :
    tensorLeft (CommAlgCat.of F F) ⋙ convPointsFunctor F H ≅ quasiSplitForm F p ρ act :=
  NatIso.ofComponents (fun R => (Subgroup.topEquiv.symm.trans
    (MulEquiv.subgroupCongr (quasiSplitFormPoints_self p ρ act R).symm)).toGrpIso)
    fun _ => rfl

/-- Characterisation: the identity automorphism is pinned only over the identity of `X` (fails if
`IsPinnedAut` did not tie the character automorphism `φ` to `a`).
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
theorem eq_of_isPinnedAut_one {ι' Y' : Type*} {X' : Type u} [Finite ι'] [AddCommGroup X']
    [AddCommGroup Y'] [Module.Finite ℤ X'] [Module.Finite ℤ Y']
    {G : SplitReductiveGroup F H ι' X' Y'} (p : G.Pinning) {φ : X' ≃+ X'}
    (h : p.IsPinnedAut 1 φ) (χ : X') : φ χ = χ := by
  have h1 := h.1 (CommAlgCat.of F (AddMonoidAlgebra F X')) (AddMonoidAlgebra.of F X')
  obtain ⟨x, hx⟩ := G.torus_surjective (AddMonoidAlgebra.single χ 1)
  have h2 := congrArg (fun g : Points F H (AddMonoidAlgebra F X') => g.val.ofConv x) h1
  change AddMonoidAlgebra.lift F (AddMonoidAlgebra F X') X' (AddMonoidAlgebra.of F X') (G.torus x) =
    AddMonoidAlgebra.lift F (AddMonoidAlgebra F X') X' ((AddMonoidAlgebra.of F X').comp
      (AddEquiv.toMultiplicative φ).toMonoidHom) (G.torus x) at h2
  rw [hx, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single, one_smul, one_smul] at h2
  change AddMonoidAlgebra.single χ (1 : F) = AddMonoidAlgebra.single (φ χ) 1 at h2
  exact (AddMonoidAlgebra.single_left_injective one_ne_zero h2).symm

/-- A pinned automorphism maps the maximal torus into itself, `a(T(R)) ⊆ T(R)` (the first
clause of `IsPinnedAut`). -/
theorem exists_torusPoint_of_mem_pinnedAut (p : G.Pinning) {a : Aut (convPointsFunctor F H)}
    (ha : a ∈ p.pinnedAut) (R : CommAlgCat.{u} F) (t : Multiplicative X →* R) :
    ∃ t' : Multiplicative X →* R,
      (a.hom.app R).hom (torusPoint (G.torus : H →ₐ[F] AddMonoidAlgebra F X) t) =
        torusPoint (G.torus : H →ₐ[F] AddMonoidAlgebra F X) t' := by
  obtain ⟨φ, h, -⟩ := ha
  exact ⟨_, h R t⟩

/-- `quasiSplitFormPoints` is the group of `R`-points of `quasiSplitForm` (by
definition). -/
theorem quasiSplitForm_obj (E : Type u) [Field E] [Algebra F E] (p : G.Pinning)
    (ρ : (E ≃ₐ[F] E) →* Out) (act : Out →* p.pinnedAut) (R : CommAlgCat.{u} F) :
    (quasiSplitForm E p ρ act).obj R = GrpCat.of (quasiSplitFormPoints E p ρ act R) :=
  rfl

end Pinned

section PrecompAut

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- `g ↦ g ∘ h` on `G(R)`, for a bialgebra endomorphism `h` of `H`. -/
def precompPoints (h : H →ₐc[k] H) (R : Type u) [CommRing R] [Algebra k R] :
    Points k H R →* Points k H R :=
  Units.map
    { toFun := fun f => WithConv.toConv (f.ofConv.comp (h : H →ₐ[k] H))
      map_one' := WithConv.ofConv_injective (AlgHom.ext fun x => by
        change algebraMap k R (Coalgebra.counit (h x)) = algebraMap k R (Coalgebra.counit x)
        rw [CoalgHomClass.counit_comp_apply])
      map_mul' := fun f g =>
        WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib f g h) }

/-- `g ↦ g ∘ h` is an involution when `h` is. -/
theorem precompPoints_precompPoints (h : H →ₐc[k] H) (hh : h.comp h = BialgHom.id k H)
    (R : Type u) [CommRing R] [Algebra k R] (g : Points k H R) :
    precompPoints h R (precompPoints h R g) = g :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x =>
    congrArg g.val.ofConv (DFunLike.congr_fun hh x)))

/-- The automorphism `g ↦ g ∘ h` of `G = Spec H` for an involutive bialgebra
endomorphism `h` of `H`. -/
def precompAut (h : H →ₐc[k] H) (hh : h.comp h = BialgHom.id k H) :
    Aut (convPointsFunctor k H) :=
  NatIso.ofComponents
    (fun R => MulEquiv.toGrpIso
      { toFun := precompPoints h R
        invFun := precompPoints h R
        left_inv := precompPoints_precompPoints h hh R
        right_inv := precompPoints_precompPoints h hh R
        map_mul' := map_mul _ })
    fun _ => rfl

end PrecompAut

/-- Inversion `n ↦ -n` on the characters `X^*(𝔾_m) = ℤ`, as a bialgebra map of `k[ℤ]`. -/
def negBialgHom (k : Type) [CommRing k] : AddMonoidAlgebra k ℤ →ₐc[k] AddMonoidAlgebra k ℤ :=
  AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id ℤ)

/-- `n ↦ -n` is an involution. -/
theorem negBialgHom_comp (k : Type) [CommRing k] :
    (negBialgHom k).comp (negBialgHom k) = BialgHom.id k _ := by
  rw [negBialgHom, ← AddMonoidAlgebra.mapDomainBialgHom_comp,
    show (-AddMonoidHom.id ℤ).comp (-AddMonoidHom.id ℤ) = AddMonoidHom.id ℤ from
      AddMonoidHom.ext neg_neg, AddMonoidAlgebra.mapDomainBialgHom_id]

section Torus

open ReductivePinningSanity

/-- The pinning of the split torus `𝔾_m` over `ℝ` (no simple roots). -/
def torusPinning : (splitTorus ℝ).Pinning :=
  ⟨emptyBase ℤ, fun i => i.1.elim, fun i => i.1.elim⟩

/-- Inversion `t ↦ t⁻¹` on `𝔾_m = Spec ℝ[ℤ]`, `g ↦ g ∘ (n ↦ -n)`. -/
def torusInv : Aut (convPointsFunctor ℝ (AddMonoidAlgebra ℝ ℤ)) :=
  precompAut (negBialgHom ℝ) (negBialgHom_comp ℝ)

/-- The point `n ↦ u^n` of `𝔾_m(A)` of a unit `u ∈ Aˣ`. -/
def gmPoint {A : Type} [CommRing A] [Algebra ℝ A] (u : Aˣ) :
    Points ℝ (AddMonoidAlgebra ℝ ℤ) A :=
  torusPoint (BialgHom.id ℝ (AddMonoidAlgebra ℝ ℤ) : AddMonoidAlgebra ℝ ℤ →ₐ[ℝ] _)
    ((Units.coeHom A).comp (zpowersHom Aˣ u))

/-- `gmPoint u` takes the character `n` to `u^n`. -/
theorem gmPoint_val {A : Type} [CommRing A] [Algebra ℝ A] (u : Aˣ) (n : ℤ) :
    (gmPoint u).val.ofConv (AddMonoidAlgebra.single n 1) = ((u ^ n : Aˣ) : A) := by
  change AddMonoidAlgebra.lift ℝ A ℤ _ (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- A point of `𝔾_m` is determined by its values on the characters `n ∈ ℤ`. -/
theorem points_ext {A : Type} [CommRing A] [Algebra ℝ A]
    {g g' : Points ℝ (AddMonoidAlgebra ℝ ℤ) A}
    (h : ∀ n : ℤ, g.val.ofConv (AddMonoidAlgebra.single n 1) =
      g'.val.ofConv (AddMonoidAlgebra.single n 1)) : g = g' :=
  Units.ext (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext h (Subsingleton.elim _ _)))

/-- `u ↦ gmPoint u` is injective. -/
theorem gmPoint_injective {A : Type} [CommRing A] [Algebra ℝ A] {u v : Aˣ}
    (h : gmPoint u = gmPoint v) : u = v := by
  have := congrArg (fun g : Points ℝ (AddMonoidAlgebra ℝ ℤ) A =>
    g.val.ofConv (AddMonoidAlgebra.single 1 1)) h
  simp only [gmPoint_val, zpow_one] at this
  exact Units.ext this

/-- Inversion takes the point of `u` to the point of `u⁻¹`. -/
theorem torusInv_gmPoint (A : CommAlgCat.{0} ℝ) (u : Aˣ) :
    (torusInv.hom.app A).hom (gmPoint u) = gmPoint u⁻¹ := by
  refine points_ext fun n => ?_
  change (gmPoint u).val.ofConv (negBialgHom ℝ (AddMonoidAlgebra.single n 1)) = _
  rw [negBialgHom, AddMonoidAlgebra.mapDomainBialgHom_single, gmPoint_val, gmPoint_val]
  simp

/-- An algebra map `f` takes the point of `u` to the point of `f u`. -/
theorem pointsMap_gmPoint {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) (u : Aˣ) :
    pointsMap ℝ (AddMonoidAlgebra ℝ ℤ) f (gmPoint u) = gmPoint (Units.map (f : A →* B) u) := by
  refine points_ext fun n => ?_
  change f ((gmPoint u).val.ofConv _) = _
  rw [gmPoint_val, gmPoint_val, ← map_zpow, Units.coe_map]
  rfl

/-- Inversion is pinned over `n ↦ -n` on `X^*(𝔾_m) = ℤ` (the torus is all of `𝔾_m`; there
are no simple roots to permute). -/
theorem isPinnedAut_torusInv : torusPinning.IsPinnedAut torusInv (AddEquiv.neg ℤ) := by
  constructor
  · intro R t
    change precompPoints (negBialgHom ℝ) R (torusPoint
      (BialgHom.id ℝ (AddMonoidAlgebra ℝ ℤ) : AddMonoidAlgebra ℝ ℤ →ₐ[ℝ] _) t) =
      torusPoint (BialgHom.id ℝ (AddMonoidAlgebra ℝ ℤ) : AddMonoidAlgebra ℝ ℤ →ₐ[ℝ] _)
        (t.comp (AddEquiv.toMultiplicative (AddEquiv.neg ℤ)).toMonoidHom)
    refine points_ext (A := R) fun n => ?_
    change AddMonoidAlgebra.lift ℝ R ℤ t (negBialgHom ℝ (AddMonoidAlgebra.single n 1)) =
      AddMonoidAlgebra.lift ℝ R ℤ (t.comp (AddEquiv.toMultiplicative (AddEquiv.neg ℤ)).toMonoidHom)
        (AddMonoidAlgebra.single n 1)
    rw [negBialgHom, AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.lift_single,
      AddMonoidAlgebra.lift_single]
    rfl
  · exact ⟨Equiv.refl _, fun i => i.1.elim⟩

/-- Characterisation: inversion, a non-trivial automorphism of `𝔾_m`, is a pinned automorphism of
the pinned split torus `(𝔾_m, 𝔾_m, 𝔾_m, ∅)` (the generator of `Out(𝔾_m) = {± 1}`).
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
theorem torusInv_mem_pinnedAut : torusInv ∈ torusPinning.pinnedAut :=
  ⟨_, isPinnedAut_torusInv⟩

/-- Inversion is an involution. -/
theorem torusInv_mul_self : torusInv * torusInv = 1 :=
  Iso.ext (NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext
    (precompPoints_precompPoints (negBialgHom ℝ) (negBialgHom_comp ℝ) R))))

open scoped Classical in
/-- The `Out`-torsor of `ℂ/ℝ` valued in the pinned automorphisms of `𝔾_m`, complex
conjugation acting by inversion. -/
def torusAct : (ℂ ≃ₐ[ℝ] ℂ) →* torusPinning.pinnedAut where
  toFun σ := if σ = Complex.conjAe then ⟨torusInv, torusInv_mem_pinnedAut⟩ else 1
  map_one' := if_neg conjAe_ne_one.symm
  map_mul' σ τ := by
    rcases galois_cases σ with rfl | rfl <;> rcases galois_cases τ with rfl | rfl <;>
      simp [conjAe_mul_self, conjAe_ne_one.symm, Subtype.ext_iff, torusInv_mul_self]

/-- `torusAct conj` is inversion. -/
theorem torusAct_conj : (torusAct Complex.conjAe).1 = torusInv := by
  simp [torusAct]

/-- `torusAct 1` is the identity. -/
theorem torusAct_one : (torusAct 1).1 = 1 := by
  rw [map_one, OneMemClass.coe_one]

/-- Complex conjugation maps `i ⊗ 1` to `-i ⊗ 1 = (i ⊗ 1)⁻¹`. -/
theorem map_conj_iUnit : Units.map (Algebra.TensorProduct.map Complex.conjAe.toAlgHom
    (AlgHom.id ℝ ℝ) : ℂ ⊗[ℝ] ℝ →* ℂ ⊗[ℝ] ℝ) iUnit = iUnit⁻¹ := by
  refine Units.ext ?_
  change Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ ℝ)
    (Complex.I ⊗ₜ[ℝ] (1 : ℝ)) = Complex.I⁻¹ ⊗ₜ[ℝ] (1 : ℝ)
  rw [Algebra.TensorProduct.map_tmul]
  congr 1
  simp [Complex.inv_I]

/-- Test (`U(1)(ℝ)` is the unit circle): `i ⊗ 1`, of norm one, is an `ℝ`-point of the
quasi-split form of the pinned split torus `𝔾_m` over `ℝ` twisted by `ℂ/ℝ` through inversion.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
theorem gmPoint_iUnit_mem_quasiSplitFormPoints :
    gmPoint iUnit ∈ quasiSplitFormPoints ℂ torusPinning (MonoidHom.id _) torusAct
      (CommAlgCat.of ℝ ℝ) := by
  refine Subgroup.mem_iInf.mpr fun σ => ?_
  change ((torusAct σ).1.hom.app
    ((tensorLeft (CommAlgCat.of ℝ ℂ)).obj (CommAlgCat.of ℝ ℝ))).hom (pointsMap ℝ _
    (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id ℝ ℝ)) (gmPoint iUnit)) = gmPoint iUnit
  rw [pointsMap_gmPoint]
  rcases galois_cases σ with rfl | rfl
  · rw [torusAct_one]
    change gmPoint _ = gmPoint _
    congr 1
  · rw [torusAct_conj, map_conj_iUnit, torusInv_gmPoint, inv_inv]

/-- Test (`U(1)(ℝ)` is the unit circle): `2 ⊗ 1`, of norm `4`, is not an `ℝ`-point of the
quasi-split form of `𝔾_m` twisted through inversion (it is a point of the split form).
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
theorem gmPoint_twoUnit_not_mem_quasiSplitFormPoints :
    gmPoint twoUnit ∉ quasiSplitFormPoints ℂ torusPinning (MonoidHom.id _) torusAct
      (CommAlgCat.of ℝ ℝ) := by
  intro h
  have h₀ : ((torusAct Complex.conjAe).1.hom.app
      ((tensorLeft (CommAlgCat.of ℝ ℂ)).obj (CommAlgCat.of ℝ ℝ))).hom (pointsMap ℝ _
      (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ ℝ)) (gmPoint twoUnit)) =
        gmPoint twoUnit :=
    Subgroup.mem_iInf.mp h Complex.conjAe
  rw [pointsMap_gmPoint, torusAct_conj, torusInv_gmPoint] at h₀
  have h' := congrArg Units.val (inv_eq_iff_eq_inv.mp (gmPoint_injective h₀))
  change Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ ℝ)
    ((2 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) = (2 : ℂ)⁻¹ ⊗ₜ[ℝ] (1 : ℝ) at h'
  rw [Algebra.TensorProduct.map_tmul] at h'
  have h2 := congrArg (Algebra.TensorProduct.rid ℝ ℝ ℂ) h'
  simp only [Algebra.TensorProduct.rid_tmul, one_smul, map_ofNat] at h2
  norm_num at h2

/-- Test (`U(1)(ℝ)` is the unit circle): no `ℝ`-point of the quasi-split form `G^ρ` is
`2 ⊗ 1`. Fails if `quasiSplitForm` were the untwisted base change `R ↦ G(ℂ ⊗ R)`.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
theorem quasiSplitForm_val_ne_gmPoint_twoUnit
    (x : (quasiSplitForm ℂ torusPinning (MonoidHom.id _) torusAct).obj (CommAlgCat.of ℝ ℝ)) :
    x.1 ≠ gmPoint twoUnit := by
  obtain ⟨y, hy⟩ := x
  rintro (rfl : y = gmPoint twoUnit)
  exact gmPoint_twoUnit_not_mem_quasiSplitFormPoints hy

end Torus

section Inner

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A `k`-point `g ∈ G(k)`, seen in `G(R)` and pushed to `G(S)`, is `g` seen in `G(S)`. -/
theorem pointsMap_pointsMap_ofId {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (f : R →ₐ[k] S) (g : Points k H k) :
    pointsMap k H f (pointsMap k H (Algebra.ofId k R) g) = pointsMap k H (Algebra.ofId k S) g :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => f.commutes _))

/-- The inner automorphism `x ↦ g x g⁻¹` of `G` by a point `g ∈ G(k)`. -/
def innerAut (g : Points k H k) : Aut (convPointsFunctor k H) :=
  NatIso.ofComponents
    (fun R => (MulAut.conj (pointsMap k H (Algebra.ofId k R) g)).toGrpIso)
    fun {R S} f => GrpCat.hom_ext (MonoidHom.ext fun (x : Points k H R) => by
      change pointsMap k H (Algebra.ofId k S) g * pointsMap k H f.hom x *
          (pointsMap k H (Algebra.ofId k S) g)⁻¹ =
        pointsMap k H f.hom (pointsMap k H (Algebra.ofId k R) g * x *
          (pointsMap k H (Algebra.ofId k R) g)⁻¹)
      rw [map_mul, map_mul, map_inv, pointsMap_pointsMap_ofId])

end Inner

section GL2

open ReductivePinningSanity.GL2

variable {k : Type} [CommRing k] [IsDomain k]

omit [IsDomain k] in
/-- `det [[0, 1], [1, 0]] = -1` is a unit. -/
theorem isUnit_det_weyl : IsUnit (![![(0 : k), 1], ![1, 0]] 0 0 * ![![(0 : k), 1], ![1, 0]] 1 1 -
    ![![(0 : k), 1], ![1, 0]] 0 1 * ![![(0 : k), 1], ![1, 0]] 1 0) := by
  simp

/-- The Weyl element `w = [[0, 1], [1, 0]] ∈ GL₂(k)`. -/
def weylPoint : Points k (GL2 k) k :=
  Points.ofAlgHom k (GL2 k) (liftGL2 ![![(0 : k), 1], ![1, 0]] isUnit_det_weyl)

omit [IsDomain k] in
/-- The matrix coefficients of `w`. -/
theorem weylPoint_val (i j : Fin 2) :
    (pointsMap k (GL2 k) (Algebra.ofId k k) weylPoint).val.ofConv (x i j) =
      ![![(0 : k), 1], ![1, 0]] i j := by
  change algebraMap k k (liftGL2 ![![(0 : k), 1], ![1, 0]] isUnit_det_weyl (x i j)) = _
  rw [liftGL2_x]
  rfl

/-- Characterisation (exclusion): conjugation by the Weyl element `w` is an automorphism of
`GL₂` that maps the diagonal torus to itself but is not pinned: it sends the simple root group
`u_α(y) = [[1, y], [0, 1]]` to `u_{-α}(y) = [[1, 0], [y, 1]]`, not to a simple root group. Fails
if `pinnedAut` admitted every automorphism of `G`, or every automorphism preserving `T`.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
theorem innerAut_weylPoint_not_mem_pinnedAut :
    innerAut weylPoint ∉ (gl2Pinning (k := k)).pinnedAut := by
  rintro ⟨φ, -, π, hπ⟩
  have hmem : true ∈ (gl2Pinning (k := k)).base.support := Finset.mem_singleton_self true
  have hπi : π ⟨true, hmem⟩ = ⟨true, hmem⟩ :=
    Subtype.ext (Finset.mem_singleton.mp (π ⟨true, hmem⟩).2)
  have h := hπ ⟨true, hmem⟩ (CommAlgCat.of k k) 1
  rw [hπi] at h
  change pointsMap k _ (Algebra.ofId k k) weylPoint * rootPoint (rootHomGL2 k true) (1 : k) *
    (pointsMap k _ (Algebra.ofId k k) weylPoint)⁻¹ = rootPoint (rootHomGL2 k true) (1 : k) at h
  rw [mul_inv_eq_iff_eq_mul] at h
  have h00 := congrArg (fun g : Points k (GL2 k) k => g.val.ofConv (x 0 0)) h
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, rootHomGL2_true_x, weylPoint_val] at h00
  simp at h00

end GL2

section Matched

variable {F : Type u} [Field F] {ι₁ ι₂ Y₁ X₂ Y₂ : Type*} {X₁ : Type u} [Finite ι₁] [Finite ι₂]
  [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂] [Module.Finite ℤ X₁]
  [Module.Finite ℤ Y₁] [Module.Finite ℤ X₂] [Module.Finite ℤ Y₂] {A₁ A₂ : Type u} [CommRing A₁]
  [HopfAlgebra F A₁] [CommRing A₂] [HopfAlgebra F A₂] {G₁ : SplitReductiveGroup F A₁ ι₁ X₁ Y₁}
  {G₂ : SplitReductiveGroup F A₂ ι₂ X₂ Y₂} {p₁ : G₁.Pinning} {p₂ : G₂.Pinning}
  (ψ : RootPairing.Isogeny G₁.rootDatum p₁.base G₂.rootDatum p₂.base)

/-- A `ℚ`-linear automorphism of `ℚ ⊗ X` fixing every `1 ⊗ x` is the identity. -/
theorem eq_one_of_tmul {X : Type*} [AddCommGroup X] (f : ℚ ⊗[ℤ] X ≃ₗ[ℚ] ℚ ⊗[ℤ] X)
    (h : ∀ x, f ((1 : ℚ) ⊗ₜ[ℤ] x) = (1 : ℚ) ⊗ₜ[ℤ] x) : f = 1 := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.AlgebraTensorModule.ext fun q x => ?_)
  have hq : q ⊗ₜ[ℤ] x = q • ((1 : ℚ) ⊗ₜ[ℤ] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [LinearEquiv.coe_coe, hq, LinearEquiv.map_smul, h]
  rfl

/-- Characterisation (the actions must induce `Out_{1,2}` on characters): if some `θ ∈ Out_{1,2}`
acts non-trivially on `X^*(T₁) ⊗ ℚ` (e.g. `θ = -1` for the root datum of `𝔾_m`), the trivial
action on `G₁` is incompatible and no pair is matched through it.
Catalogue: nt-def-matched-appari-s-quasi-split-forms. -/
theorem not_areMatched_one_left {θ : ψ.outGroup}
    (hθ : (θ : (ℚ ⊗[ℤ] X₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] X₁) × (ℚ ⊗[ℤ] Y₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] Y₁)).1 ≠ 1)
    (act₂ : ψ.outGroup →* p₂.pinnedAut) (H₁ H₂ : CommAlgCat.{u} F ⥤ GrpCat.{u}) :
    ¬ AreMatched ψ 1 act₂ H₁ H₂ := by
  rintro ⟨h₁, -, -⟩
  obtain ⟨φ, hφ, hθφ⟩ := h₁ θ
  rw [MonoidHom.one_apply, OneMemClass.coe_one] at hφ
  refine hθ (eq_one_of_tmul _ fun x => ?_)
  have hx := hθφ x
  rwa [eq_of_isPinnedAut_one p₁ hφ x] at hx

/-- Degenerate case (`ρ = 1`, `E = F`): for compatible pinned actions the split groups
`G₁(F ⊗ -) ≅ G₁`, `G₂(F ⊗ -) ≅ G₂` themselves are matched.
Catalogue: nt-def-matched-appari-s-quasi-split-forms. -/
theorem areMatched_self (act₁ : ψ.outGroup →* p₁.pinnedAut) (act₂ : ψ.outGroup →* p₂.pinnedAut)
    (h₁ : ∀ θ : ψ.outGroup, ∃ φ : X₁ ≃+ X₁, p₁.IsPinnedAut (act₁ θ) φ ∧
      ∀ x, (θ : (ℚ ⊗[ℤ] X₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] X₁) × (ℚ ⊗[ℤ] Y₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] Y₁)).1
        ((1 : ℚ) ⊗ₜ[ℤ] φ x) = (1 : ℚ) ⊗ₜ[ℤ] x)
    (h₂ : ∀ θ : ψ.outGroup, ∃ φ : X₂ ≃+ X₂, p₂.IsPinnedAut (act₂ θ) φ ∧
      ∀ x, (θ : (ℚ ⊗[ℤ] X₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] X₁) × (ℚ ⊗[ℤ] Y₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] Y₁)).1
        (ψ.weightEquiv ((1 : ℚ) ⊗ₜ[ℤ] φ x)) = ψ.weightEquiv ((1 : ℚ) ⊗ₜ[ℤ] x)) :
    AreMatched ψ act₁ act₂ (tensorLeft (CommAlgCat.of F F) ⋙ convPointsFunctor F A₁)
      (tensorLeft (CommAlgCat.of F F) ⋙ convPointsFunctor F A₂) := by
  refine ⟨h₁, h₂, F, inferInstance, inferInstance, inferInstance, inferInstance, 1, ?_, ?_⟩
  · exact ⟨isoQuasiSplitFormSelf p₁ 1 act₁⟩
  · exact ⟨isoQuasiSplitFormSelf p₂ 1 act₂⟩

/-- Characterisation: the torsor is shared, so for `G₁ = G₂` with the same action a matched pair
consists of isomorphic groups (independent twists would allow `(G, U(1))`-type pairs).
Catalogue: nt-def-matched-appari-s-quasi-split-forms. -/
theorem AreMatched.nonempty_iso {G : SplitReductiveGroup F A₁ ι₁ X₁ Y₁} {p : G.Pinning}
    {ψ : RootPairing.Isogeny G.rootDatum p.base G.rootDatum p.base}
    (act : ψ.outGroup →* p.pinnedAut) {H₁ H₂ : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    (h : AreMatched ψ act act H₁ H₂) : Nonempty (H₁ ≅ H₂) := by
  obtain ⟨-, -, E, _, _, _, _, ρ, ⟨e₁⟩, ⟨e₂⟩⟩ := h
  exact ⟨e₁ ≪≫ e₂.symm⟩

end Matched

section SL2

/-- The group functor `SL₂` over `ℚ`, `A ↦ SL₂(A)`. -/
def sl2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) A)
  map f := GrpCat.ofHom (Matrix.SpecialLinearGroup.map f.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Matrix.ext fun _ _ => rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Matrix.ext fun _ _ => rfl))

/-- `-1 = diag(-1, -1) ∈ SL₂(A)`. -/
def negOne (A : Type) [CommRing A] : Matrix.SpecialLinearGroup (Fin 2) A :=
  ⟨Matrix.scalar (Fin 2) (-1), by simp⟩

/-- `-1` lies in the (scheme-theoretic) centre `μ₂` of `SL₂`. -/
theorem negOne_mem_center (R : CommAlgCat.{0} ℚ) : negOne R ∈ center sl2 R := by
  refine ⟨trivial, fun S f h _ => ?_⟩
  have hmap : (sl2.map f).hom (negOne R) = negOne S :=
    Subtype.ext (Matrix.ext fun i j => by
      change f.hom (Matrix.scalar (Fin 2) (-1 : R) i j) = Matrix.scalar (Fin 2) (-1 : S) i j
      by_cases hij : i = j <;> simp [hij])
  rw [hmap]
  have hc : negOne S ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) S) :=
    Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨-1, by norm_num, rfl⟩
  exact (Subgroup.mem_center_iff.mp hc h).symm

/-- A point of the centre of `SL₂` squares to `1` (it is `± 1`). -/
theorem mul_self_eq_one_of_mem_center {R : CommAlgCat.{0} ℚ}
    {g : Matrix.SpecialLinearGroup (Fin 2) R} (hg : g ∈ center sl2 R) : g * g = 1 := by
  have hc : g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R) :=
    Subgroup.mem_center_iff.mpr fun h => (hg.2 R (𝟙 R) h trivial).symm
  obtain ⟨r, hr, hrg⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  refine Subtype.ext ?_
  change (g : Matrix (Fin 2) (Fin 2) R) * g = 1
  rw [← hrg, ← map_mul, ← sq, ← Fintype.card_fin 2, hr, map_one]

end SL2

end AlgebraicGroup.Sanity

namespace AlgebraicGeometry.Scheme

open MonObj

/-- Characterisation: the identity section lands in `J⁰`, `e(s) ∈ (J_s)°`.
Catalogue: nt-con-identity-component-of-a-group-scheme. -/
theorem identity_mem_fiberwiseIdentityComponent {S : Scheme.{u}} (J : Over S) [GrpObj J] (s : S) :
    η[J].left s ∈ fiberwiseIdentityComponent J := by
  have hs : J.hom (η[J].left s) = s := by
    rw [← Scheme.Hom.comp_apply, Over.w η[J]]
    rfl
  show η[J].left s ∈ connectedComponentIn (J.hom ⁻¹' {J.hom (η[J].left s)})
    (η[J].left (J.hom (η[J].left s)))
  rw [hs]
  exact mem_connectedComponentIn hs

/-- Characterisation: each fibre `J⁰ ∩ J_s = (J_s)°` is connected. Fails for the global
component of `e(s)`: `μ₂` over `ℤ_(2)` is connected, its generic fibre is two points.
Catalogue: nt-con-identity-component-of-a-group-scheme. -/
theorem isPreconnected_fiberwiseIdentityComponent_inter {S : Scheme.{u}} (J : Over S) [GrpObj J]
    (s : S) : IsPreconnected (fiberwiseIdentityComponent J ∩ J.hom ⁻¹' {s}) := by
  have h : fiberwiseIdentityComponent J ∩ J.hom ⁻¹' {s} =
      connectedComponentIn (J.hom ⁻¹' {s}) (η[J].left s) := by
    ext x
    constructor
    · rintro ⟨hx, hxs⟩
      have hxs' : J.hom x = s := hxs
      change x ∈ connectedComponentIn (J.hom ⁻¹' {J.hom x}) (η[J].left (J.hom x)) at hx
      rwa [hxs'] at hx
    · intro hx
      have hxs₀ : x ∈ J.hom ⁻¹' {s} := connectedComponentIn_subset _ _ hx
      have hxs : J.hom x = s := hxs₀
      refine ⟨?_, hxs₀⟩
      change x ∈ connectedComponentIn (J.hom ⁻¹' {J.hom x}) (η[J].left (J.hom x))
      rwa [hxs]
  rw [h]
  exact isPreconnected_connectedComponentIn

/-- Agreement: over a field, `J⁰` is the identity component `G°` (`Spec K` is one point).
Catalogue: nt-con-identity-component-of-a-group-scheme. -/
theorem fiberwiseIdentityComponent_eq_identityComponent {K : Type u} [Field K]
    (G : Over (Spec (.of K))) [GrpObj G] : fiberwiseIdentityComponent G = identityComponent G := by
  have hs (a b : PrimeSpectrum K) : a = b := PrimeSpectrum.ext
    ((Ideal.eq_bot_of_prime a.asIdeal).trans (Ideal.eq_bot_of_prime b.asIdeal).symm)
  ext x
  have h1 : G.hom ⁻¹' {G.hom x} = Set.univ :=
    Set.eq_univ_of_forall fun y => show G.hom y = G.hom x from hs _ _
  show x ∈ connectedComponentIn (G.hom ⁻¹' {G.hom x}) (η[G].left (G.hom x)) ↔
    x ∈ connectedComponent (η[G].left (IsLocalRing.closedPoint K))
  rw [h1, connectedComponentIn_univ, hs (G.hom x) (IsLocalRing.closedPoint K)]

end AlgebraicGeometry.Scheme

namespace AlgebraicGroup.Sanity

open AlgebraicGeometry.AffineGroupScheme.Example

section ZExtensionDegenerate

/-- The trivial commutative group functor `A ↦ 1` over `ℚ`. -/
def trivialComm : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0} :=
  (Functor.const _).obj (CommGrpCat.of PUnit)

/-- The trivial commutative group functor is a torus (`n = 0`, split over `ℚ`). -/
theorem isTorus_trivialComm : AlgebraicTorus.IsTorus trivialComm := by
  refine ⟨⟨CommAlgCat.of ℚ ℚ, ⟨{ homEquiv := ?_, homEquiv_comp := ?_ }⟩⟩, ℚ, inferInstance,
    inferInstance, 0, inferInstance, inferInstance, fun R _ _ _ _ =>
      { toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => rfl,
        right_inv := fun _ => funext fun i => i.elim0,
        map_mul' := fun _ _ => funext fun i => i.elim0 },
    fun _ _ _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  · exact
      { toFun := fun _ => (1 : PUnit)
        invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId ℚ _)
        left_inv := fun f => CommAlgCat.hom_ext (Subsingleton.elim _ _)
        right_inv := fun _ => rfl }
  · intros
    rfl

/-- The map `1 → 1` of group functors into the trivial torus. -/
def trivialToComm : trivialGroup ℚ ⟶ trivialComm ⋙ forget₂ CommGrpCat GrpCat where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- The map `1 → 1` from the trivial torus into the trivial group. -/
def commToTrivial : trivialComm ⋙ forget₂ CommGrpCat GrpCat ⟶ trivialGroup ℚ where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

end ZExtensionDegenerate

section PointsFunctor

open MonObj Opposite WithConv

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The convolution monoid of `k`-algebra maps `H → R` is the monoid of maps
`op R ⟶ op H` into the group object `op H` of `(CommAlgCat k)ᵒᵖ` (product `μ = comul`). -/
def convMulEquivHom (R : CommAlgCat.{u} k) :
    WithConv (H →ₐ[k] R) ≃* (op R ⟶ op (CommAlgCat.of k H)) where
  toFun f := (CommAlgCat.ofHom f.ofConv).op
  invFun g := toConv g.unop.hom
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f g := by
    apply Quiver.Hom.unop_inj
    ext x
    simp [Hom.mul_def, AlgHom.convMul_apply]

/-- `convPointsFunctor k H ≅ HopfAlgebra.pointsFunctor k H`, on `R`-points the units of
the convolution monoid `H →ₐ[k] R` carried to the group `op R ⟶ op H` of `yonedaGrpObj`. -/
def convPointsFunctorIsoPointsFunctor :
    convPointsFunctor k H ≅ HopfAlgebra.pointsFunctor k H :=
  NatIso.ofComponents
    (fun R => ((Units.mapEquiv (convMulEquivHom k H R)).trans toUnits.symm).toGrpIso)
    fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- Characterisation (agreement with the library): the group functor
`convPointsFunctor k H` (`R ↦ Points k H R`) is isomorphic to the library's
`HopfAlgebra.pointsFunctor k H` (`R ↦ Alg_k(H, R)` with the convolution group, as `yonedaGrpObj`
of the cogroup `H`), naturally in `R`.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
theorem nonempty_convPointsFunctor_iso_pointsFunctor :
    Nonempty (convPointsFunctor k H ≅ HopfAlgebra.pointsFunctor k H) :=
  ⟨convPointsFunctorIsoPointsFunctor k H⟩

end PointsFunctor

end AlgebraicGroup.Sanity

