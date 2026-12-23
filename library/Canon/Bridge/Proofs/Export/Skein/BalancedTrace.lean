import Canon.Bridge.Proofs.Export.Skein.EdgeFormGluing
import Canon.Bridge.Proofs.MullerSkein.EdgeClassIff
import Canon.Bridge.Proofs.MullerSkein.Gluing
import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Bridge.Proofs.MullerSkein.Model
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Skein.ChekhovFock
import Canon.Skein.MarkedSurface
import Canon.Skein.Muller.SkeinAlgebra

/-!
# Balanced traces of the skein algebra of marked tangles

The embedding of the algebra of links in the balanced algebra passes to the skein algebra of
marked tangles of a triangulated surface of any universe and to the balanced Chekhov–Fock algebra
of the labelling of the sides; every class of an edge goes to the monomial of the shifted edge.

## Main results

* `Export.exists_balancedEmbedding_of_isTriangulation`.
* `Export.repr_chekhovFockHom`: coefficients under a map of quantum tori.
-/

noncomputable section

open scoped Manifold ContDiff
open MulOpposite

namespace Export

/-- The opposite of the Chekhov–Fock algebra of gluing data at `v⁻¹` embeds in the Chekhov–Fock
algebra of the labelling at `v`, monomials going to monomials. -/
theorem exists_chekhovFockHom {E F E' F' : Type*} [Fintype E] [Fintype F] [Fintype F']
    {R : Type*} [CommRing R] (G : Canon.TriangleGluing E F) {side : F' → Fin 3 → E'}
    (eE : E ≃ E') (eF : F ≃ F') (h : ∀ f k, eE (G.side f k) = side (eF f) k) (v : Rˣ) :
    ∃ θ : (G.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ →ₐ[R] Skein.ChekhovFock R v side,
      Function.Injective θ ∧
      ∀ a, θ (op (Canon.BasedQuantumTorus.monomial v⁻¹ _ a)) =
        Skein.ChekhovFock.monomial v side (a ∘ eE.symm) := by
  let f : (E → ℤ) → (Skein.QuantumTorus R v (Surface.edgeForm side))ᵐᵒᵖ := fun a =>
    op (Skein.QuantumTorus.e v (Surface.edgeForm side) (a ∘ eE.symm))
  let g := Canon.BasedQuantumTorus.lift (u := v⁻¹) (L := G.skewAdjacency) f
    (by simp only [f, show (0 : E → ℤ) ∘ eE.symm = 0 from rfl, Skein.QuantumTorus.e_zero,
      op_one]) fun a b => by
      have hswap : Surface.edgeForm side (b ∘ eE.symm) (a ∘ eE.symm) =
          -Surface.edgeForm side (a ∘ eE.symm) (b ∘ eE.symm) := by
        simp only [Surface.edgeForm, AddMonoidHom.mk'_apply, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simp only [f]
      rw [← op_mul, Skein.QuantumTorus.e_mul_e, hswap,
        edgeForm_eq_dotProduct_skewAdjacency G eE eF h, ← op_smul, inv_zpow', add_comm]
      rfl
  let θ : (G.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ →ₐ[R] Skein.ChekhovFock R v side :=
    (AlgEquiv.opOp R _).symm.toAlgHom.comp (AlgHom.op g)
  have hθ : ∀ a, θ (op (Canon.BasedQuantumTorus.monomial v⁻¹ _ a)) =
      Skein.QuantumTorus.e v (Surface.edgeForm side) (a ∘ eE.symm) := fun a =>
    congrArg unop (Canon.BasedQuantumTorus.lift_monomial f _ _ a)
  refine ⟨θ, ?_, fun a => by rw [hθ, Skein.ChekhovFock.monomial_eq_e]⟩
  have hinj : Function.Injective fun a : E → ℤ => a ∘ eE.symm := fun a b hab =>
    funext fun i => by simpa using congrFun hab (eE i)
  let θ' := θ.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap
  have hind : LinearIndependent R
      (θ' ∘ Canon.BasedQuantumTorus.basis v⁻¹ G.skewAdjacency) := by
    rw [show θ' ∘ Canon.BasedQuantumTorus.basis v⁻¹ G.skewAdjacency =
        Skein.QuantumTorus.basis v (Surface.edgeForm side) ∘ (fun a => a ∘ eE.symm) from
      funext fun a => by
        simp only [θ', Function.comp_apply, Skein.QuantumTorus.basis_apply,
          Canon.BasedQuantumTorus.basis_apply]
        exact hθ a]
    exact (Skein.QuantumTorus.basis v (Surface.edgeForm side)).linearIndependent.comp _ hinj
  have hd := Submodule.range_ker_disjoint hind
  rw [(Canon.BasedQuantumTorus.basis v⁻¹ G.skewAdjacency).span_eq, disjoint_iff,
    top_inf_eq] at hd
  have hinj' : Function.Injective θ' := LinearMap.ker_eq_bot.1 hd
  exact fun x y hxy => unop_injective (hinj' (a₁ := unop x) (a₂ := unop y) hxy)

open Classical in
/-- The exponent of the edge `e` pushed off the marked points, on each edge: one at the edge
itself plus the pairs of corners, the second following the first counterclockwise, that begin
with `e` and end with that edge. -/
theorem edgeVector_comp_symm {E F E' F' : Type*} [Fintype F] [Fintype F']
    (G : Canon.TriangleGluing E F) {side : F' → Fin 3 → E'} (eE : E ≃ E') (eF : F ≃ F')
    (h : ∀ f k, eE (G.side f k) = side (eF f) k) (i : E) :
    G.edgeVector i ∘ eE.symm = fun j => (if eE i = j then 1 else 0) +
      (Set.ncard {p : (F' × Fin 3) × (F' × Fin 3) |
        Relation.ReflTransGen (fun a b => Surface.CornerGlued side b a) p.1 p.2 ∧
          side p.1.1 p.1.2 = eE i ∧ side p.2.1 (p.2.2 + 2) = j} : ℤ) := by
  funext j
  obtain ⟨j, rfl⟩ := eE.surjective j
  simp only [Function.comp_apply, eE.symm_apply_apply, eE.apply_eq_iff_eq,
    Canon.TriangleGluing.edgeVector]
  rw [add_comm, add_right_inj, Nat.cast_inj, Canon.TriangleGluing.fanCount]
  let e : F × Fin 3 ≃ F' × Fin 3 := eF.prodCongr (Equiv.addRight 1)
  rw [← Set.ncard_image_of_injective _ (e.prodCongr e).injective]
  congr 1
  ext ⟨c, c'⟩
  obtain ⟨c, rfl⟩ := e.surjective c
  obtain ⟨c', rfl⟩ := e.surjective c'
  have h3 : c'.2 + 1 + 2 = c'.2 := by
    rw [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero]
  rw [show (e c, e c') = (e.prodCongr e) (c, c') from rfl,
    (e.prodCongr e).injective.mem_set_image]
  simp only [Set.mem_ofPred_eq, G.reflTransGen_nextCorner_iff eE eF h]
  simp [e, ← h, h3, Prod.map]

open Skein.MullerSkein Canon.MarkedSurface in
open Classical in
/-- **The balanced trace of the skein algebra of marked tangles**: an injective map to the
Chekhov–Fock algebra with balanced values, sending each class of each edge to the monomial of the
shifted edge. -/
theorem exists_balancedEmbedding_of_isTriangulation {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}
    (MS : Skein.MarkedSurface S (U : Set S)ᶜ) {F E : Type*} [Fintype F] [Fintype E]
    (Δ : Surface.IdealTriangulation U F E) (hΔ : IsTriangulation MS.orientation Δ)
    {R : Type*} [CommRing R] (v : Rˣ) :
    ∃ μ : Skein.MullerSkein MS.orientation ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R]
        Skein.ChekhovFock R v Δ.side,
      Function.Injective μ ∧ (∀ x, μ x ∈ Skein.ChekhovFock.balanced v Δ.side) ∧
      ∀ e x, IsEdgeClass MS.orientation v Δ e x →
        μ x = Skein.ChekhovFock.monomial v Δ.side fun j => (if e = j then 1 else 0) +
          (Set.ncard {p : (F × Fin 3) × (F × Fin 3) |
            Relation.ReflTransGen (fun a b => Surface.CornerGlued Δ.side b a) p.1 p.2 ∧
              Δ.side p.1.1 p.1.2 = e ∧ Δ.side p.2.1 (p.2.2 + 2) = j} : ℤ) := by
  obtain ⟨M, Φ, Δ₀, ho, himg, hM, hj, hinv, -, hside₀, hface₀⟩ :=
    exists_model_triangulation MS.orientation MS.finite MS.subset_boundary Δ
  have hΔ₀ := (isTriangulation_iff_of_diffeomorph Φ hj hinv ho himg hside₀ hface₀).2 hΔ
  obtain ⟨o', ho', hs⟩ := hΔ₀.2.2.2.1
  obtain ⟨T₂, eE, eF, hside, hface, -⟩ := Δ₀.exists_other ho' hs
  have hsideΔ : ∀ f k, eE (T₂.gluing.side f k) = Δ.side (eF f) k := fun f k => by
    rw [← hside₀]; exact hside f k
  obtain ⟨ψ, hψ, hval⟩ := T₂.exists_bijective_algHom_liftValue hM v
  obtain ⟨μ₂, hμ₂, hbal₂, hval₂⟩ := hM.hasBalancedTraces_any v T₂
  obtain ⟨τ, hτ, hτv, -⟩ := T₂.exists_torusEmbedding hM μ₂ hμ₂ hbal₂ hval₂
  obtain ⟨κ, hκ, hκm, -⟩ :=
    T₂.gluing.exists_edgeTorusHom (T₂.not_transGen_nextCorner hM) v (R := R)
  obtain ⟨θ, hθ, hθm⟩ := exists_chekhovFockHom T₂.gluing eE eF hsideΔ v
  -- the two descriptions of the marked points
  have hc : (M.punctured : Set M.carrier)ᶜ = M.marked := compl_compl _
  obtain ⟨hid, hid'⟩ : Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
        (M.punctured : Set M.carrier)ᶜ id ∧
      Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.punctured : Set M.carrier)ᶜ
        (M.marked : Set M.carrier) id := by
    rw [hc, and_self_iff]
    exact ⟨contMDiff_id, Function.injective_id, fun x => Manifold.Orientation.preservesAt_id _ x,
      fun _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩
  let Ψ := ((map hj R (v ^ 2)).comp (map hid R (v ^ 2))).comp ψ
  have hΨ : Function.Bijective Ψ :=
    (Function.Bijective.comp
      ⟨Function.LeftInverse.injective (map_leftInverse hj hinv Φ.symm_apply_apply (v ^ 2)),
        Function.LeftInverse.surjective (map_leftInverse hinv hj Φ.apply_symm_apply (v ^ 2))⟩
      ⟨Function.LeftInverse.injective (map_leftInverse hid hid' (fun _ => rfl) (v ^ 2)),
        Function.LeftInverse.surjective (map_leftInverse hid' hid (fun _ => rfl) (v ^ 2))⟩).comp hψ
  let μ := ((θ.comp κ).comp τ).comp (AlgEquiv.ofBijective Ψ hΨ).symm.toAlgHom
  have hsingle : ∀ i, θ (κ (Canon.BasedQuantumTorus.gen v T₂.gluing.orientationMatrix i)) =
      Skein.ChekhovFock.monomial v Δ.side (T₂.gluing.edgeVector i ∘ eE.symm) := fun i => by
    rw [Canon.BasedQuantumTorus.gen, hκm, ← hθm]
    simp [Pi.single_apply, ite_smul]
  refine ⟨μ, ((hθ.comp hκ).comp hτ).comp (AlgEquiv.ofBijective Ψ hΨ).symm.injective,
    fun x => ?_, fun e x hx => ?_⟩
  · have hmem : ∀ y, θ (κ y) ∈ Skein.ChekhovFock.balanced v Δ.side := fun y => by
      induction y using Canon.BasedQuantumTorus.induction_on with
      | algebraMap r => simp only [AlgHom.commutes, Subalgebra.algebraMap_mem]
      | monomial a =>
        rw [hκm, hθm, Skein.ChekhovFock.monomial_eq_e]
        refine Skein.QuantumTorus.e_mem_latticeSubalgebra (fun f => ?_)
        have hB : T₂.gluing.IsBalanced (∑ i, a i • T₂.gluing.edgeVector i) :=
          Finset.sum_induction _ T₂.gluing.IsBalanced (fun _ _ => .add) (.zero _) fun i _ g => by
            obtain ⟨m, hm⟩ :=
              T₂.gluing.isBalanced_edgeVector (T₂.not_transGen_nextCorner hM) i g
            exact ⟨a i * m, by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination a i * hm⟩
        obtain ⟨g, rfl⟩ := eF.surjective f
        simpa only [Function.comp_apply, ← hsideΔ, eE.symm_apply_apply] using hB g
      | mul y z hy hz => simpa only [map_mul] using mul_mem hy hz
      | add y z hy hz => simpa only [map_add] using add_mem hy hz
    exact hmem _
  · obtain ⟨y, rfl⟩ : ∃ y, map hj R (v ^ 2) y = x :=
      Function.LeftInverse.surjective (map_leftInverse hinv hj Φ.apply_symm_apply (v ^ 2)) x
    rw [isEdgeClass_map_iff Φ hj hinv ho himg hside₀ hface₀] at hx
    obtain ⟨i, rfl⟩ := eE.surjective e
    obtain ⟨L, hL, rfl⟩ := Δ₀.exists_isEdgeLink_of_isEdgeClass hM ho' hs eE eF hside hface
      (hasLiftExchange hM v) hid (fun _ => rfl) hx
    rw [← edgeVector_comp_symm T₂.gluing eE eF hsideΔ, ← hsingle]
    change θ (κ (τ ((AlgEquiv.ofBijective Ψ hΨ).symm _))) = _
    rw [← hτv i L hL]
    congr 3
    rw [AlgEquiv.symm_apply_eq]
    change _ = map hj R (v ^ 2) (map hid R (v ^ 2) (ψ _))
    rw [hval]

/-- A map of quantum tori that sends monomials to monomials keeps the coefficients. -/
theorem repr_chekhovFockHom {E F E' F' : Type*} [Fintype E] [Fintype F] [Fintype F']
    {R : Type*} [CommRing R] {G : Canon.TriangleGluing E F} {side : F' → Fin 3 → E'}
    (eE : E ≃ E') {v : Rˣ} (θ : (G.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ →ₐ[R] Skein.ChekhovFock R v side)
    (hθ : ∀ a, θ (op (Canon.BasedQuantumTorus.monomial v⁻¹ _ a)) =
      Skein.ChekhovFock.monomial v side (a ∘ eE.symm))
    (x : G.ChekhovFockAlgebra v⁻¹) (a : E → ℤ) :
    (Skein.QuantumTorus.basis v (Surface.edgeForm side)).repr (θ (op x)) (a ∘ eE.symm) =
      (Canon.BasedQuantumTorus.basis v⁻¹ G.skewAdjacency).repr x a := by
  classical
  refine LinearMap.congr_fun
    (f := (Finsupp.lapply (a ∘ eE.symm)).comp
      ((Skein.QuantumTorus.basis v (Surface.edgeForm side)).repr.toLinearMap.comp
        (θ.toLinearMap.comp (opLinearEquiv R).toLinearMap)))
    (g := (Finsupp.lapply a).comp
      (Canon.BasedQuantumTorus.basis v⁻¹ G.skewAdjacency).repr.toLinearMap)
    ((Canon.BasedQuantumTorus.basis v⁻¹ G.skewAdjacency).ext fun b => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply,
    coe_opLinearEquiv, Finsupp.lapply_apply, Module.Basis.repr_self]
  rw [Canon.BasedQuantumTorus.basis_apply, hθ, Skein.ChekhovFock.monomial_eq_e,
    Skein.QuantumTorus.repr_e]
  simp only [Finsupp.single_apply]
  have hinj : Function.Injective fun b : E → ℤ => b ∘ eE.symm :=
    eE.symm.surjective.injective_comp_right
  by_cases h : b = a
  · simp [h]
  · rw [if_neg (fun e => h (hinj e)), if_neg h]

end Export

end
