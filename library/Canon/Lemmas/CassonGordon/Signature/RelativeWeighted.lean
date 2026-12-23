/-
Weighted relative cup forms of a compact space inside a closed manifold with a group action.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.CassonGordon.Signature.EigenSignature
import Canon.Lemmas.CassonGordon.Signature.ClassRepresentation
import Canon.Lemmas.Duality.Oriented.RelativeInertia

/-!
# Weighted relative cup forms

Let a group `G` act on a compact `X`, keeping a closed `S`, and on a closed oriented manifold `V`,
keeping the orientation, and let `j : X → V` be injective and equivariant, open off `S`.  For an
even rational weight the real relative cup form of `(X, S)`, weighted by the weight, has the
signature of the weighted intersection form of `V` on the classes with compact support in the
image of the complement of `S`.

## Main definitions

* `AlgebraicTopology.relativeRep`: the representation on relative cohomology.

## Main results

* `AlgebraicTopology.Oriented.signatureOn_weighted_classesIn_eq_relative`.
-/

open Set Module QuadraticMap MonoidAlgebra Pointwise

noncomputable section

namespace AlgebraicTopology

section Action

variable (G : Type) [Group G] (X : Type) [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- The representation of `G` on `H^k(X, S; ℝ)` for an invariant `S`: pull-back along the
inverse. -/
def relativeRep (S : Set X) (hS : ∀ g : G, MapsTo (g • ·) S S) (k : ℕ) :
    Representation ℝ G (relativeCohomology ℝ X ℝ S k) where
  toFun g :=
    relativeCohomology.map ℝ ℝ k ((Homeomorph.smul g⁻¹ : X ≃ₜ X) : C(X, X)) (hS g⁻¹)
  map_one' :=
    (relativeCohomology.map_congr ℝ ℝ k _ (mapsTo_id S)
      (show ((Homeomorph.smul (1 : G)⁻¹ : X ≃ₜ X) : C(X, X)) = ContinuousMap.id X from
        ContinuousMap.ext fun x => by simp)).trans (relativeCohomology.map_id ℝ ℝ S k _)
  map_mul' g h :=
    (relativeCohomology.map_congr ℝ ℝ k _ ((hS h⁻¹).comp (hS g⁻¹))
      (show ((Homeomorph.smul (g * h)⁻¹ : X ≃ₜ X) : C(X, X)) =
          ((Homeomorph.smul h⁻¹ : X ≃ₜ X) : C(X, X)).comp (Homeomorph.smul g⁻¹ : X ≃ₜ X) from
        ContinuousMap.ext fun x => by simp [mul_smul])).trans
      (relativeCohomology.map_comp ℝ ℝ k _ _ (hS h⁻¹) (hS g⁻¹) _)

variable {G X}

/-- The value on the class of a relative cocycle. -/
theorem relativeRep_mk {S : Set X} (hS : ∀ g : G, MapsTo (g • ·) S S) {k : ℕ} (g : G)
    (φ : relativeCocycles ℝ X ℝ S k) :
    relativeRep G X S hS k g (Submodule.Quotient.mk φ) = Submodule.Quotient.mk
      (relativeCocycleMap ℝ ℝ k ((Homeomorph.smul g⁻¹ : X ≃ₜ X) : C(X, X)) (hS g⁻¹) φ) :=
  rfl

/-- A translation which fixes a chain keeps the cup values on it. -/
theorem linearCombination_cup_map_of_push_eq {p q n : ℕ} (f : C(X, X)) {z : singularChain X n}
    (hz : singularChainPush n f z = z) (φ : singularCochain X ℝ p) (ψ : singularCochain X ℝ q) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) p q n
        (singularCochainMap ℝ ℝ p f φ) (singularCochainMap ℝ ℝ q f ψ)) z =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) p q n φ ψ) z := by
  conv_rhs => rw [← hz]
  rw [← linearCombination_singularCochainMap_eq (R := ℝ), singularCochainMap_cochainCupAux]

/-- An action fixing the chain keeps the relative cup form. -/
theorem apply_relativeRep {S : Set X} (hS : ∀ g : G, MapsTo (g • ·) S S) {k n : ℕ}
    {z : singularChain X n}
    (hz : ∀ g : G, singularChainPush n ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) z = z)
    {P : LinearMap.BilinForm ℝ (relativeCohomology ℝ X ℝ S k)} (hP : P.IsSymm)
    (hPv : ∀ φ : relativeCocycles ℝ X ℝ S k, P (Submodule.Quotient.mk φ) (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) k k n φ.1 φ.1) z)
    (g : G) (x y : relativeCohomology ℝ X ℝ S k) :
    P (relativeRep G X S hS k g x) (relativeRep G X S hS k g y) = P x y := by
  have hsq : ∀ u, P (relativeRep G X S hS k g u) (relativeRep G X S hS k g u) = P u u := by
    intro u
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    rw [relativeRep_mk, hPv, hPv]
    exact linearCombination_cup_map_of_push_eq _ (hz g⁻¹) φ.1 φ.1
  have h := hsq (x + y)
  simp only [map_add, LinearMap.add_apply, hsq, hP.eq y x,
    hP.eq (relativeRep G X S hS k g y) (relativeRep G X S hS k g x)] at h
  linarith

end Action

namespace Oriented

variable {G : Type} [CommGroup G] {X V : Type} [TopologicalSpace X] [TopologicalSpace V]
  [T2Space V] [CompactSpace V] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [MulAction G V] [ContinuousConstSMul G V] {S : Set X} {N : Set X} {n m : ℕ}
  {O : singularChain V n → V → Prop} {L : Submodule ℤ (singularChain X (m + 1))}

/-- **A weighted relative cup form.**  It has the signature of the weighted intersection form of
the closed manifold on the classes with compact support off the image of `S`. -/
theorem signatureOn_weighted_classesIn_eq_relative (hO : IsOrientation O) (hn : n ≠ 0)
    (hk : m + 1 + (m + 1) = n) (he : Even (m + 1))
    (hfg : L.FG) (hL : L ≤ relativeCycles X S (m + 1))
    (hgen : relativeCycles X S (m + 1) ≤
      L ⊔ singularChainsIn X S (m + 1) ⊔ LinearMap.range (singularChainBoundary X (m + 1 + 1)))
    (hSc : IsClosed S) (hS : ∀ g : G, MapsTo (g • ·) S S) (hN : IsOpen N) (hSN : S ⊆ N)
    (H : C(unitInterval × N, N)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x) : X) ∈ S)
    (h1S : ∀ x : N, (x : X) ∈ S → H (1, x) = x) (j : C(X, V)) (hj : Function.Injective j)
    (hjeq : ∀ (g : G) (x : X), j (g • x) = g • j x) (hjo : IsOpen (j '' Sᶜ))
    {z : singularChain X n}
    (hzS : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1))
    (hz : ∀ g : G, singularChainPush n ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) z = z)
    (hzO : ∀ x ∈ j '' Sᶜ, O (singularChainPush n j z) x)
    {P : LinearMap.BilinForm ℝ (relativeCohomology ℝ X ℝ S (m + 1))} (hP : P.IsSymm)
    (hPv : ∀ φ : relativeCocycles ℝ X ℝ S (m + 1),
      P (Submodule.Quotient.mk φ) (Submodule.Quotient.mk φ) = Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) (m + 1) (m + 1) n φ.1 φ.1) z)
    {q : ℚ[G]} (hq : q.mapDomain (·⁻¹) = q) :
    ((selfPairing hO hk).weighted (cohomologyRep G V (m + 1)) q).signatureOn
        (classesIn (j '' Sᶜ) (m + 1)) =
      LinearMap.BilinForm.signatureOn (P.compl₂ ((relativeRep G X S hS (m + 1)).asAlgebraHom
        (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q))) ⊤ := by
  classical
  have := finiteDimensional_middle hO hn hk
  have := finiteDimensional_relativeCohomology_real hfg hL hgen
  set ρ := cohomologyRep G V (m + 1)
  set σ := relativeRep G X S hS (m + 1)
  set qR := MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q
  set B := selfPairing hO hk
  set U := j '' Sᶜ
  set Pq : LinearMap.BilinForm ℝ (relativeCohomology ℝ X ℝ S (m + 1)) :=
    P.compl₂ (σ.asAlgebraHom qR)
  -- the invariance of the open piece
  have hU : ∀ g : G, g • U = U := fun g => by
    have hsub : ∀ g : G, g • U ⊆ U := fun g => by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨g • x, fun h => hx (by simpa using hS g⁻¹ h), hjeq g x⟩
    refine (hsub g).antisymm fun v hv => ?_
    rw [mem_smul_set_iff_inv_smul_mem]
    exact hsub g⁻¹ (smul_mem_smul_set hv)
  obtain ⟨f, hf, hfΨ, hspan⟩ := exists_ratSpan_classesIn hO hk hfg hgen hSc hN hSN H h0 h1 h1S
    j hj hjo hzS hzO P.toQuadraticMap fun φ => hPv φ
  -- the form between restrictions
  have hval : ∀ Ψ Φ : compactSupportCocycles U (m + 1),
      P (realRestriction j hj Ψ) (realRestriction j hj Φ) =
        (B (cocycleClass (show Ψ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Ψ.2.2))
          (cocycleClass (show Φ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Φ.2.2)) : ℝ) := by
    have hsq : ∀ Ψ : compactSupportCocycles U (m + 1),
        P (realRestriction j hj Ψ) (realRestriction j hj Ψ) =
          (B (cocycleClass (show Ψ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Ψ.2.2))
            (cocycleClass (show Ψ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Ψ.2.2)) : ℝ) :=
      fun Ψ => (hPv ⟨_, realCochain_map_mem_relativeCocycles j hj Ψ.2⟩).trans
        (linearCombination_cup_realCochain_map hO hk j hj hzS hzO (Ψ := Ψ.1) Ψ.2.2 Ψ.2)
    intro Ψ Φ
    have h := hsq (Ψ + Φ)
    rw [map_add] at h
    simp only [map_add, LinearMap.add_apply, hsq, hP.eq (realRestriction j hj Φ)] at h
    have hadd : cocycleClass (show (Ψ + Φ).1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from (Ψ + Φ).2.2) =
        cocycleClass (show Ψ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Ψ.2.2) +
          cocycleClass (show Φ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Φ.2.2) := rfl
    rw [hadd] at h
    simp only [map_add, LinearMap.add_apply, Rat.cast_add] at h
    have hsymm : B (cocycleClass (show Φ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Φ.2.2))
          (cocycleClass (show Ψ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Ψ.2.2)) =
        B (cocycleClass (show Ψ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Ψ.2.2))
          (cocycleClass (show Φ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Φ.2.2)) :=
      (selfPairing_isSymm hO hk he).eq _ _
    rw [hsymm] at h
    linarith
  -- translates of restrictions are restrictions of translates
  have htr : ∀ (g : G) (Φ : compactSupportCocycles U (m + 1)),
      ∃ Φ' : compactSupportCocycles U (m + 1),
        σ g (realRestriction j hj Φ) = realRestriction j hj Φ' ∧
          cocycleClass (show Φ'.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Φ'.2.2) =
            ρ g (cocycleClass (show Φ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Φ.2.2)) := by
    intro g Φ
    have h := singularCochainMap_mem_compactSupportCocycles (Homeomorph.smul g⁻¹ : V ≃ₜ V) Φ.2
    have heq : ((Homeomorph.smul g⁻¹ : V ≃ₜ V) : V → V) ⁻¹' U = U := by
      conv_rhs => rw [← hU g]
      ext y
      rw [mem_smul_set_iff_inv_smul_mem]
      rfl
    rw [heq] at h
    refine ⟨⟨_, h⟩, ?_, rfl⟩
    refine (relativeRep_mk hS g _).trans (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
    funext τ
    show ((Φ.1 _ : ℚ) : ℝ) = ((Φ.1 _ : ℚ) : ℝ)
    refine congrArg (fun s => ((Φ.1 s : ℚ) : ℝ)) (SingularSimplex.ext_toMap fun t => ?_)
    simp only [toMap_singularSimplexMap]
    exact hjeq g⁻¹ _
  -- the weighted form on the images of rational classes
  have hQ : ∀ x : classesIn U (m + 1),
      Pq.toQuadraticMap (f x) = ((B.weighted ρ q (x : singularCohomologyB ℚ V ℚ (m + 1)) x : ℚ) : ℝ) := by
    intro x
    obtain ⟨Ψ, hx, hfx⟩ := hfΨ x
    show P (f x) (σ.asAlgebraHom qR (f x)) = _
    rw [LinearMap.BilinForm.weighted_apply, hfx, ← hx]
    clear hq
    induction q using MonoidAlgebra.induction_on with
    | of g =>
      obtain ⟨Φ', hΦ', hcl⟩ := htr g Ψ
      simp only [qR, MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single, map_one,
        Representation.asAlgebraHom_single_one, hΦ', hval, hcl]
    | add a b ha hb => simp only [qR, map_add, LinearMap.add_apply, ha, hb, Rat.cast_add]
    | smul r a ha =>
      have hr : MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) (r • a) =
          (r : ℝ) • MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) a := by
        ext h
        simp
      simp only [qR, hr, map_smul, LinearMap.smul_apply, ha, smul_eq_mul, Rat.cast_mul]
  -- the radical of the form is in that of the weighted one
  have hrad : ∀ d, d ∈ P.toQuadraticMap.radical → d ∈ Pq.toQuadraticMap.radical := by
    intro d hd
    obtain ⟨hd0, hd1⟩ := mem_radical_iff'.1 hd
    have hdy : ∀ y, P d y = 0 := fun y => by
      have h := hd1 y
      simp only [LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply,
        hP.eq y d] at h hd0
      linarith
    refine mem_radical_iff'.2 ⟨hdy _, fun y => ?_⟩
    show Pq (d + y) (d + y) = Pq y y
    have h1 : Pq y d = 0 := by
      show P y (σ.asAlgebraHom qR d) = 0
      rw [LinearMap.BilinForm.apply_asAlgebraHom_real (apply_relativeRep hS hz hP hPv) ?_, hP.eq,
        hdy]
      ext g
      show Finsupp.mapDomain (·⁻¹) qR.coeff g = _
      conv_lhs => rw [← inv_inv g]
      rw [Finsupp.mapDomain_apply inv_injective]
      simp only [qR, MonoidAlgebra.coeff_mapRingHom]
      exact congrArg _ (by conv_lhs => rw [← hq]
                           exact Finsupp.mapDomain_apply inv_injective q.coeff g)
    have h2 : ∀ v, Pq d v = 0 := fun v => hdy _
    simp [h1, h2]
  obtain ⟨hp, hn'⟩ := QuadraticForm.sigPos_eq_of_ratSpan
    ((B.weighted ρ q).toQuadraticMap.restrict (classesIn U (m + 1))) f hf hQ fun y => by
      obtain ⟨r, hr, hy⟩ := hspan y
      exact ⟨r, hr, hrad _ hy⟩
  obtain ⟨e1, e2⟩ : sigPos (Pq.toQuadraticMap.restrict ⊤) = sigPos Pq.toQuadraticMap ∧
      sigNeg (Pq.toQuadraticMap.restrict ⊤) = sigNeg Pq.toQuadraticMap :=
    ⟨QuadraticForm.sigPos_eq_of_comp_eq (p₁ := LinearMap.id) Function.surjective_id
      (p₂ := (Submodule.topEquiv : _ ≃ₗ[ℝ] _).toLinearMap) (Submodule.topEquiv).surjective (by ext x; rfl),
     QuadraticForm.sigNeg_eq_of_comp_eq (p₁ := LinearMap.id) Function.surjective_id
      (p₂ := (Submodule.topEquiv : _ ≃ₗ[ℝ] _).toLinearMap) (Submodule.topEquiv).surjective (by ext x; rfl)⟩
  rw [LinearMap.BilinForm.signatureOn, LinearMap.BilinForm.signatureOn, e1, e2, hp, hn']

end Oriented

end AlgebraicTopology
