/-
The complex points of a composite of affine Hamiltonian schemes.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CompositeQuotient
import Canon.Lemmas.Hopf.ReductiveLinearlyReductive
import Canon.Lemmas.InvariantTheory.Comodule.QuotientPoints

/-!
# The points of a composite

Let `X` and `Y` be affine Hamiltonian schemes of finite type with a common reductive middle group
`G`.  The complex points of their composite are those of the quotient by `G` of the set of the
points `(x, y)` of `X × Y` with `μ_X(x) + μ_Y(y) = 0`: every point comes from such a pair, and two
pairs give the same point exactly when the closures of their orbits meet, so when they lie in one
orbit if the orbits are closed.

## Main definitions

* `HamiltonianAction.pairZeros a b`: the pairs with `μ_X(x) + μ_Y(y) = 0`.
* `HamiltonianAction.pairOrbit a b p`: the orbit of a pair.
* `HamiltonianAction.pairClosure S`: the Zariski closure of a set of pairs.

## Main results

* `HamiltonianAlgebra.IsComposite.exists_pointQuotient`: the points of the composite.
-/

noncomputable section

open TensorProduct RightComodule Algebra.TensorProduct AffineGroup ShortProofs.GoodLocus

namespace HamiltonianAction

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} {G : ComplexAlgebraicGroup}

/-- The pairs `(x, y)` of points with `μ(x) + ν(y) = 0` for the moment maps `μ` and `ν` of two
actions. -/
def pairZeros (a : HamiltonianAction P G) (b : HamiltonianAction Q G) :
    Set ((A →ₐ[ℂ] ℂ) × (B →ₐ[ℂ] ℂ)) :=
  {p | ∀ ξ, p.1 (a.comoment ξ) + p.2 (b.comoment ξ) = 0}

/-- The orbit of a pair of points under the diagonal action. -/
def pairOrbit (a : HamiltonianAction P G) (b : HamiltonianAction Q G)
    (p : (A →ₐ[ℂ] ℂ) × (B →ₐ[ℂ] ℂ)) : Set ((A →ₐ[ℂ] ℂ) × (B →ₐ[ℂ] ℂ)) :=
  Set.range fun g ↦ (p.1.comp (a.act g), p.2.comp (b.act g))

/-- The Zariski closure of a set of pairs of points: the common zeros of the functions on the
product that vanish on the set. -/
def pairClosure (S : Set ((A →ₐ[ℂ] ℂ) × (B →ₐ[ℂ] ℂ))) : Set ((A →ₐ[ℂ] ℂ) × (B →ₐ[ℂ] ℂ)) :=
  {r | ∀ F : A ⊗[ℂ] B, (∀ p ∈ S, productMap p.1 p.2 F = 0) → productMap r.1 r.2 F = 0}

/-- A pair lies in its orbit. -/
theorem self_mem_pairOrbit (a : HamiltonianAction P G) (b : HamiltonianAction Q G)
    (p : (A →ₐ[ℂ] ℂ) × (B →ₐ[ℂ] ℂ)) : p ∈ pairOrbit a b p :=
  ⟨(1 : Points ℂ G.functions ℂ).hom, Prod.ext
    ((congrArg p.1.comp (point_one a.isAlgebraCoaction)).trans p.1.comp_id)
    ((congrArg p.2.comp (point_one b.isAlgebraCoaction)).trans p.2.comp_id)⟩

/-- Two orbits that meet are equal. -/
theorem mem_pairOrbit_of_mem (a : HamiltonianAction P G) (b : HamiltonianAction Q G)
    {p p' r : (A →ₐ[ℂ] ℂ) × (B →ₐ[ℂ] ℂ)} (h : r ∈ pairOrbit a b p) (h' : r ∈ pairOrbit a b p') :
    p' ∈ pairOrbit a b p := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨g', hg'⟩ := h'
  have key : ∀ {C : Type} [CommRing C] [Algebra ℂ C] {R : PoissonAlgebra ℂ C}
      (c : HamiltonianAction R G) {x x' : C →ₐ[ℂ] ℂ}, x'.comp (c.act g') = x.comp (c.act g) →
        x.comp (c.act (Points.of g * (Points.of g')⁻¹).hom) = x' := fun c x x' h ↦ by
    have hc := c.isAlgebraCoaction
    calc x.comp (hc.point (Points.of g * (Points.of g')⁻¹).hom)
        = (x.comp (c.act g)).comp (hc.point (Points.of g')⁻¹.hom) := by rw [point_mul]; rfl
      _ = x'.comp (hc.point (Points.of g' * (Points.of g')⁻¹).hom) := by rw [← h, point_mul]; rfl
      _ = x' := by rw [mul_inv_cancel, point_one, AlgHom.comp_id]
  exact ⟨_, Prod.ext (key a (congrArg Prod.fst hg')) (key b (congrArg Prod.snd hg'))⟩

/-- **The points of a Hamiltonian reduction.**  The points of the spectrum of the invariant
functions on the zero fibre of a product are the pairs where the moment maps have sum zero, up to
the relation that the closures of the orbits meet. -/
theorem exists_pointQuotient [Algebra.Smooth ℂ G.functions] [Algebra.FiniteType ℂ (A ⊗[ℂ] B)]
    (a : HamiltonianAction P G) (b : HamiltonianAction Q G) {μ : G.functions →ₗ[ℂ] ℂ}
    (hμ : IsNormalizedIntegral μ) {W : Type} [CommRing W] [Algebra ℂ W]
    {π : (a.tensor b).isAlgebraCoaction.invariantSubalgebra →ₐ[ℂ] W} (hπ : Function.Surjective π)
    (hI : ∀ s, s.1 ∈ (a.tensor b).zeroFibreIdeal → π s = 0)
    (hI' : ∀ s, π s = 0 → s.1 ∈ (a.tensor b).zeroFibreIdeal.radical) :
    ∃ q : pairZeros a b → (W →ₐ[ℂ] ℂ), Function.Surjective q ∧
      (∀ p s, q p (π s) = productMap p.1.1 p.1.2 s.1) ∧
      ∀ p p', q p = q p' ↔
        (pairClosure (pairOrbit a b p) ∩ pairClosure (pairOrbit a b p')).Nonempty := by
  have hP := (a.tensor b).isAlgebraCoaction
  let v : (A →ₐ[ℂ] ℂ) × (B →ₐ[ℂ] ℂ) → (A ⊗[ℂ] B →ₐ[ℂ] ℂ) := fun p ↦ productMap p.1 p.2
  have hv : ∀ x, v (x.comp includeLeft, x.comp includeRight) = x := fun x ↦ by
    ext c
    · simp [v]
    · simp [v, ← Algebra.TensorProduct.one_def]
  have hvξ : ∀ p ξ, v p ((a.tensor b).comoment ξ) = p.1 (a.comoment ξ) + p.2 (b.comoment ξ) :=
    fun p ξ ↦ by simp [v]
  have hvI : ∀ p ∈ pairZeros a b, (a.tensor b).zeroFibreIdeal ≤ RingHom.ker (v p) := fun p hp ↦
    Ideal.span_le.2 <| by
      rintro _ ⟨ξ, rfl⟩
      exact (hvξ p ξ).trans (hp ξ)
  -- the map of points
  let q : pairZeros a b → (W →ₐ[ℂ] ℂ) := fun p ↦
    AlgHom.liftOfSurjective π hπ ((v p).comp hP.invariantSubalgebra.val) fun s hs ↦
      (RingHom.ker_isPrime (v p)).radical_le_iff.2 (hvI p p.2) (hI' s hs)
  have hq : ∀ p s, q p (π s) = v p s := fun p s ↦ AlgHom.liftOfSurjective_apply ..
  have hqq : ∀ p p', q p = q p' ↔ ∀ x ∈ (a.tensor b).coaction.invariants, v p x = v p' x :=
    fun p p' ↦ by
      refine ⟨fun h x hx ↦ ?_, fun h ↦ AlgHom.ext fun z ↦ ?_⟩
      · exact (hq p ⟨x, hx⟩).symm.trans ((congrArg (· (π ⟨x, hx⟩)) h).trans (hq p' ⟨x, hx⟩))
      · obtain ⟨s, rfl⟩ := hπ z
        rw [hq, hq]
        exact h s s.2
  -- the closures of the orbits
  have hcl : ∀ p r, r ∈ pairClosure (pairOrbit a b p) ↔
      ∀ F, orbitMap hP (v p) F = 0 → v r F = 0 := fun p r ↦ by
    refine forall_congr' fun F ↦ imp_congr_left ?_
    have hg : ∀ g : G.Point, g (orbitMap hP (v p) F) =
        v (p.1.comp (a.act g), p.2.comp (b.act g)) F := fun g ↦ by
      have h1 : g (orbitMap hP (v p) F) = v p ((a.tensor b).act g F) := by
        rw [act_eq_reynolds]
        exact apply_orbitMap_linear hP (v p) g.toLinearMap F
      rw [h1, tensor_act, ← AlgHom.comp_apply]
      congr 1
      ext c <;> simp [v]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun g ↦
        (hg g).trans (h _ ⟨g, rfl⟩)
    · rintro _ ⟨g, rfl⟩
      exact (hg g).symm.trans (by rw [h, map_zero])
  refine ⟨q, fun w ↦ ?_, hq, fun p p' ↦ ?_⟩
  · obtain ⟨x, hx, hxw⟩ := hP.exists_algHom hμ (a.tensor b).isStable_zeroFibreIdeal hI w
    refine ⟨⟨(x.comp includeLeft, x.comp includeRight), fun ξ ↦ ?_⟩, AlgHom.ext fun z ↦ ?_⟩
    · rw [← hvξ, hv]
      exact hx _ (Ideal.subset_span ⟨ξ, rfl⟩)
    · obtain ⟨s, rfl⟩ := hπ z
      rw [hq, hv, hxw]
  · rw [hqq, hP.forall_invariants_eq_iff hμ]
    refine ⟨fun ⟨y, hy, hy'⟩ ↦ ⟨(y.comp includeLeft, y.comp includeRight), ?_, ?_⟩,
      fun ⟨r, hr, hr'⟩ ↦ ⟨v r, (hcl p r).1 hr, (hcl p' r).1 hr'⟩⟩
    · exact (hcl p _).2 (by rwa [hv])
    · exact (hcl p' _).2 (by rwa [hv])

end HamiltonianAction

namespace HamiltonianAlgebra

open HamiltonianAction

variable {G₁ G₂ G₃ : ComplexAlgebraicGroup}
  {X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₂))}
  {Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₂) (fun _ : Unit ↦ G₃))}
  {Z : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₃))}

/-- **The points of a composite over a reductive group.**  They are the points of the quotient by
the middle group of the set of the pairs `(x, y)` with `μ_X(x) + μ_Y(y) = 0`: a map `q` from this
set, given by functions on `X × Y`, is onto the points of `Z`, and two pairs have the same image
exactly when the closures of their orbits meet.  If the orbits are closed, then two pairs have the
same image exactly when they lie in one orbit. -/
theorem IsComposite.exists_pointQuotient (hG : HopfAlgebra.IsReductive ℂ G₂.functions)
    (hX : Algebra.FiniteType ℂ X.carrier) (hY : Algebra.FiniteType ℂ Y.carrier)
    (h : IsComposite X Y Z) {a : HamiltonianAction X.poisson G₂} (ha : a = X.action (.inr ()))
    {b : HamiltonianAction Y.poisson G₂} (hb : b = Y.action (.inl ())) :
    ∃ q : pairZeros a b → (Z.carrier →ₐ[ℂ] ℂ), Function.Surjective q ∧
      (∀ f, ∃ F : X.carrier ⊗[ℂ] Y.carrier, ∀ p, q p f = productMap p.1.1 p.1.2 F) ∧
      (∀ p p', q p = q p' ↔
        (pairClosure (pairOrbit a b p) ∩ pairClosure (pairOrbit a b p')).Nonempty) ∧
      ((∀ p ∈ pairZeros a b, pairClosure (pairOrbit a b p) = pairOrbit a b p) →
        ∀ p p', q p = q p' ↔ p'.1 ∈ pairOrbit a b p) := by
  have := hG.1
  have : Nontrivial G₂.functions :=
    (Bialgebra.counitAlgHom ℂ G₂.functions).toRingHom.domain_nontrivial
  have : Algebra.FiniteType ℂ (X.carrier ⊗[ℂ] Y.carrier) :=
    Algebra.FiniteType.trans (S := X.carrier) inferInstance inferInstance
  obtain ⟨μ, hμ⟩ := RightComodule.exists_isNormalizedIntegral hG.hasStableComplements
  obtain ⟨π, hπ, -⟩ := h.exists_quotient hμ (d := a.tensor b) (by rw [ha, hb]; rfl) rfl rfl rfl rfl
  obtain ⟨q, hq, hreg, hfib⟩ := HamiltonianAction.exists_pointQuotient a b hμ hπ.1
    (fun s ↦ (hπ.2 s).2) fun s hs ↦ Ideal.le_radical ((hπ.2 s).1 hs)
  refine ⟨q, hq, fun f ↦ (hπ.1 f).elim fun s hs ↦ ⟨s.1, fun p ↦ hs ▸ hreg p s⟩, hfib,
    fun hcl p p' ↦ ?_⟩
  rw [hfib, hcl p p.2, hcl p' p'.2]
  exact ⟨fun ⟨r, hr, hr'⟩ ↦ mem_pairOrbit_of_mem a b hr hr',
    fun h ↦ ⟨p', h, self_mem_pairOrbit a b p'⟩⟩

end HamiltonianAlgebra
