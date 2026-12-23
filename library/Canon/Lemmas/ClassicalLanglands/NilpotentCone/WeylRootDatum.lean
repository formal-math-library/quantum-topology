/-
The Weyl group of a maximal torus of a reductive group and that of its root datum.
-/
import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.TorusCentralizer

/-!
# The Weyl group of a reductive group

The Weyl group of a maximal torus `T` of a connected reductive group consists of the automorphisms
of `Lie T` by which the Weyl group of the root datum acts, and only the points of `T` act trivially
on `Lie T`.

## Main results

* `HopfAlgebra.TorusWeyl.mem_torusWeylGroup_iff_exists_weylGroup`: the Weyl group of the root datum.
* `HopfAlgebra.TorusWeyl.adjoint_eq_self_iff`: the points that act trivially.
-/

noncomputable section

open Module RootPairing WithConv

universe u

namespace HopfAlgebra.TorusWeyl

section Roots

variable {k H X : Type u} [Field k] [AddCommGroup X]

variable (k X) in
/-- The automorphisms of the characters of a torus, each with its differential on the Lie algebra of
the torus. -/
def differentialPairs : Subgroup ((X ≃ₗ[ℤ] X) ×
    (PointDerivation k (AddMonoidAlgebra k X) ≃ₗ[k] PointDerivation k (AddMonoidAlgebra k X))) where
  carrier := {p | ∀ x ξ, characterDifferential (p.1 x) (p.2 ξ) = characterDifferential (k := k) x ξ}
  one_mem' _ _ := rfl
  mul_mem' hp hq x ξ := (hp _ _).trans (hq x ξ)
  inv_mem' {p} hp x ξ := (hp (p.1⁻¹ x) (p.2⁻¹ ξ)).symm.trans <|
    congrArg₂ (fun y η => characterDifferential (k := k) y η) (p.1.apply_symm_apply x)
      (p.2.apply_symm_apply ξ)

variable [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] [Module.Finite ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [Finite ι] [AddCommGroup Y]
  {R : RootDatum ι X Y}

/-- The Weyl group consists of the differentials of the products of reflections. -/
theorem mem_torusWeylGroup_iff_exists_closure (F : RootDecomposition φ R)
    {σ : PointDerivation k (AddMonoidAlgebra k X) ≃ₗ[k]
      PointDerivation k (AddMonoidAlgebra k X)} :
    σ ∈ torusWeylGroup φ ↔
      ∃ v ∈ Subgroup.closure (Set.range R.reflection), (v, σ) ∈ differentialPairs k X := by
  choose s hs hsx using F.exists_rootReflection_mem
  let r (i : ι) := (R.reflection i, s i)
  have hle : Subgroup.closure (Set.range r) ≤ differentialPairs k X := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩ x ξ
    obtain ⟨l, rfl⟩ := exists_torusVector_eq ξ
    simp only [r, hsx, map_sub, map_smul, characterDifferential_torusVector, corootMap_apply,
      R.reflection_apply, map_zsmul, smul_eq_mul, zsmul_eq_mul, root_coroot'_eq_pairing,
      pairing_same]
    push_cast
    ring
  have hfst : (Subgroup.closure (Set.range r)).map (MonoidHom.fst _ _) =
      Subgroup.closure (Set.range R.reflection) := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    rfl
  have hsnd : (Subgroup.closure (Set.range r)).map (MonoidHom.snd _ _) = torusWeylGroup φ := by
    have := finite_torusWeylGroup F.surjective
    obtain ⟨y, hy⟩ := exists_regular_integral k R
    have h := Representation.closure_reflections_eq_top_of_integral
      (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (torusWeylGroup φ).subtype)
      (fun i => characterDifferential (R.root i)) (fun i => torusVector k X (corootMap k R i))
      (fun i => (⟨s i, hs i⟩ : torusWeylGroup φ)) (characterDifferential_root_coroot k R) hsx
      (fun g i => F.exists_root_comp_eq g.2 i)
      (fun i j => ⟨_, (characterDifferential_torusVector _ _).trans (corootMap_apply j _)⟩) hy
      (fun g y hy hgy => Subtype.ext (F.eq_one_of_fixes_regular g.2 hy hgy))
    rw [MonoidHom.map_closure, ← Set.range_comp, ← (torusWeylGroup φ).range_subtype,
      MonoidHom.range_eq_map, ← h, MonoidHom.map_closure, ← Set.range_comp]
    rfl
  constructor
  · intro hσ
    rw [← hsnd] at hσ
    obtain ⟨⟨v, _⟩, hv, rfl⟩ := hσ
    exact ⟨v, hfst ▸ ⟨_, hv, rfl⟩, hle hv⟩
  · rintro ⟨v, hv, h⟩
    rw [← hfst] at hv
    obtain ⟨⟨u, τ⟩, hτ, rfl⟩ := hv
    obtain rfl : σ = τ := LinearEquiv.ext fun ξ => eq_of_forall_characterDifferential fun x => by
      obtain ⟨x, rfl⟩ := u.surjective x
      exact (h x ξ).trans (hle hτ x ξ).symm
    exact hsnd ▸ ⟨_, hτ, rfl⟩

end Roots

section Reductive

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The reflections of a root datum of a Borel pair are determined by the pair. -/
theorem range_reflection_subset [Algebra.FiniteType k H]
    {P : BorelTorus k H X} {ι ι' : Type*} {Y Y' : Type u} [AddCommGroup Y] [AddCommGroup Y']
    {R : RootDatum ι X Y} {b : R.Base} {R' : RootDatum ι' X Y'} {b' : R'.Base}
    (h : P.HasBasedRootDatum R b) (h' : P.HasBasedRootDatum R' b') :
    Set.range R.reflection ⊆ Set.range R'.reflection := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ : R.root i ∈ Set.range R'.root := h'.range_root ▸ h.range_root ▸ ⟨i, rfl⟩
  refine ⟨j, LinearEquiv.ext fun x => ?_⟩
  have h1 := DFunLike.congr_fun (BorelTorus.IsCoroot.unique P (h.isCoroot i) (hj ▸ h'.isCoroot j)) x
  have h2 : R.coroot' i x = R'.coroot' j x := h1
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply, hj, h2]

/-- **The Weyl group of a maximal torus of a connected reductive group** consists of the
automorphisms of the Lie algebra of the torus by which the Weyl group of the root datum acts. -/
theorem mem_torusWeylGroup_iff_exists_weylGroup {P : BorelTorus k H X} (hH : IsReductive k H)
    {ι : Type*} {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base}
    (hR : P.HasBasedRootDatum R b)
    {σ : PointDerivation k (AddMonoidAlgebra k X) ≃ₗ[k]
      PointDerivation k (AddMonoidAlgebra k X)} :
    σ ∈ torusWeylGroup P.torus ↔ ∃ v : R.weylGroup, ∀ x ξ,
      characterDifferential (v • x) (σ ξ) = characterDifferential (k := k) x ξ := by
  have := hH.1
  obtain ⟨κ, _, D, b, F, -, -, -, -, -, -, -, -, hP, -⟩ := P.exists_cellDatum hH
  have hrefl : Set.range D.P.reflection = Set.range R.reflection :=
    (range_reflection_subset hP hR).antisymm (range_reflection_subset hR hP)
  rw [mem_torusWeylGroup_iff_exists_closure F, hrefl, ← range_weylGroup_weightHom]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, h⟩
    exact ⟨v, h⟩
  · rintro ⟨v, h⟩
    exact ⟨_, ⟨v, rfl⟩, h⟩

/-- **A maximal torus of a connected reductive group is its own centraliser**: only the points of
the torus act trivially on its Lie algebra. -/
theorem adjoint_eq_self_iff (P : BorelTorus k H X) (hH : IsReductive k H)
    (g : WithConv (H →ₐ[k] k)) :
    (∀ ξ, lieAdjointRepresentation k H g (PointDerivation.map P.torus ξ) =
      PointDerivation.map P.torus ξ) ↔ g ∈ Set.range (torusPointHom P.torus) := by
  have := hH.1
  obtain ⟨κ, _, D, b, F, -, -, -, hred, -⟩ := P.exists_cellDatum hH
  refine ⟨FurtherTheory.mem_range_torusPointHom_of_adjoint_eq F, ?_⟩
  rintro ⟨s, rfl⟩ ξ
  have hsingle (x : X) : AddMonoidAlgebra.single x (1 : k) =
      pointConjugation s.ofConv (AddMonoidAlgebra.single x (1 : k)) := by
    have hx : s.ofConv (AddMonoidAlgebra.single x 1) *
        s.ofConv (AddMonoidAlgebra.single (-x) 1) = 1 := by
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
        ← AddMonoidAlgebra.one_def, map_one]
    have hl (t : AddMonoidAlgebra k X →ₐ[k] k) : leftShift t (AddMonoidAlgebra.single x 1) =
        t (AddMonoidAlgebra.single x 1) • AddMonoidAlgebra.single x (1 : k) := by
      simp [leftShift]
    have hr (t : AddMonoidAlgebra k X →ₐ[k] k) : rightShift t (AddMonoidAlgebra.single x 1) =
        t (AddMonoidAlgebra.single x 1) • AddMonoidAlgebra.single x (1 : k) := by
      simp [rightShift]
    have hi : pointInv s.ofConv (AddMonoidAlgebra.single x 1) =
        s.ofConv (AddMonoidAlgebra.single (-x) 1) := by
      simp [pointInv]
    change AddMonoidAlgebra.single x (1 : k) = leftShift s.ofConv
      (rightShift (pointInv s.ofConv) (AddMonoidAlgebra.single x 1))
    rw [hr, map_smul, hl, hi, smul_smul, mul_comm, hx, one_smul]
  have hs (a : AddMonoidAlgebra k X) : a = pointConjugation s.ofConv a := by
    induction a using AddMonoidAlgebra.induction_on
    · rename_i x
      exact hsingle x
    · rename_i a b ha hb
      rw [map_add, ← ha, ← hb]
    · rename_i r a ha
      rw [map_smul, ← ha]
  have hleft (t : AddMonoidAlgebra k X →ₐ[k] k) (h : H) :
      P.torus (leftShift (t.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k X)) h) =
        leftShift t (P.torus h) := by
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) h)
    simp [leftShift, ← CoalgHomClass.map_comp_comul_apply, hS]
  have hright (t : AddMonoidAlgebra k X →ₐ[k] k) (h : H) :
      P.torus (rightShift (t.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k X)) h) =
        rightShift t (P.torus h) := by
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) h)
    simp [rightShift, ← CoalgHomClass.map_comp_comul_apply, hS]
  have hinv : pointInv (s.ofConv.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k X)) =
      (pointInv s.ofConv).comp (P.torus : H →ₐ[k] AddMonoidAlgebra k X) :=
    (congrArg WithConv.ofConv (map_inv (torusPointHom P.torus) s)).symm
  have hφ (h : H) : P.torus (pointConjugation
      (s.ofConv.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k X)) h) =
      pointConjugation s.ofConv (P.torus h) := by
    change P.torus (leftShift (s.ofConv.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k X))
      (rightShift (pointInv (s.ofConv.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k X))) h)) =
      leftShift s.ofConv (rightShift (pointInv s.ofConv) (P.torus h))
    rw [hleft, hinv, hright]
  simp [lieAdjointRepresentation, PointDerivation.map, PointDerivation.adjoint, torusPointHom]
  congr 1
  exact LinearMap.ext fun h => congrArg (PointDerivation.toForm k (AddMonoidAlgebra k X) ξ)
    ((hφ h).trans (hs (P.torus h)).symm)

end Reductive

end HopfAlgebra.TorusWeyl
