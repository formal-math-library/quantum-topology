import Canon.Lemmas.AGS.GraphPresentation.Monodromies
import Canon.Lemmas.FurtherTheory.AGS.CoendCoproduct

/-!
# The monodromy around the cilium as a matrix

The monodromy of the loop around the cilium of the standard graph is the matrix of Alekseev and
Schomerus: the product of the commutators of the handles and the matrices of the marked points, with
a power of `κ_I`.

## Main definitions

* `AGS.GraphPresentation.matrixHom L V b`: the matrices on `V` of monodromies with entries in `L`.

## Main results

* `AGS.exists_isBoundaryMonodromy_eq_matrix`: the monodromy around the cilium by matrices.
-/

universe u v

open TensorProduct Hopf Hopf.LatticeAlgebra CategoryTheory MonoidalCategory MonObj BraidedCategory

noncomputable section

namespace AGS

namespace GraphPresentation

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] (L : FDRep k H) [MonObj L]

/-- The matrices on `V` of monodromies with entries in `L`, in a basis of `V`. -/
def matrixHom (V : FDRep k H) {i : Type*} [Fintype i] [DecidableEq i] (b : Module.Basis i k V.V) :
    Monodromy L →* Matrix i i (Carrier L) where
  toFun M := Matrix.of fun p q => (M V).1 (b.coord p ⊗ₜ[k] b q : Module.Dual k V.V ⊗[k] V.V)
  map_one' := by
    ext p q
    have h : ((1 : Monodromy L) V).1 (b.coord p ⊗ₜ[k] b q : Module.Dual k V.V ⊗[k] V.V) =
        η[L].1 (b.coord p (b q)) := rfl
    have h' : η[L].1 (b.coord p (b q)) = b.coord p (b q) • η[L].1 (1 : k) := by
      rw [← map_smul]
      exact congrArg η[L].1 (_root_.mul_one _).symm
    rw [Matrix.of_apply, h, h', Matrix.one_apply, b.coord_apply, b.repr_self, Finsupp.single_apply]
    by_cases hpq : p = q
    · rw [if_pos hpq, if_pos hpq.symm, one_smul]
      rfl
    · rw [if_neg hpq, if_neg fun h => hpq h.symm, zero_smul]
  map_mul' M N := by
    ext p q
    have h : (matrixComonoid V).comul.1 (b.coord p ⊗ₜ[k] b q : Module.Dual k V.V ⊗[k] V.V) =
        ∑ s, (b.coord p ⊗ₜ[k] b s) ⊗ₜ[k] (b.coord s ⊗ₜ[k] b q) := by
      rw [FurtherTheory.AGS.matrixComonoid_comul]
      have e : ∀ x, ((Vᘁ : FDRep k H) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : FDRep k H) ▷ V) ≫
          (Vᘁ : FDRep k H) ◁ (α_ V (Vᘁ : FDRep k H) V).hom ≫
            (α_ (Vᘁ : FDRep k H) V ((Vᘁ : FDRep k H) ⊗ V)).inv).1 (b.coord p ⊗ₜ[k] x) =
          (TensorProduct.assoc k (Module.Dual k V.V) V.V (Module.Dual k V.V ⊗[k] V.V)).symm
            (b.coord p ⊗ₜ[k] (FurtherNotions.ModuliAlgebra.coev V).1 x) := fun x => rfl
      rw [e, coev_apply V b, TensorProduct.tmul_sum, map_sum]
      rfl
    refine (congrArg ((M V ▷ _ ≫ L ◁ N V ≫ μ[L] : ((Vᘁ : FDRep k H) ⊗ V) ⊗ ((Vᘁ : FDRep k H) ⊗ V) ⟶
      L).1) h).trans ?_
    rw [map_sum]
    rfl

variable {L} in
/-- A power of an automorphism that is a scalar on `V` multiplies the matrix by its power. -/
theorem matrixHom_scale {θ : 𝟭 (FDRep k H) ≅ 𝟭 (FDRep k H)} {V : FDRep k H} {c : k} (h0 : c ≠ 0)
    (hc : (θ.hom.app V).1 = c • LinearMap.id) (N : ℤ) (M : Monodromy L) {i : Type*} [Fintype i]
    [DecidableEq i] (b : Module.Basis i k V.V) :
    matrixHom L V b (Monodromy.scale θ N M) = c ^ N • matrixHom L V b M := by
  let a : Aut V := θ.app V
  have ha : a.hom.1 = c • LinearMap.id := hc
  have hmul : ∀ f g : Aut V, (f * g).hom.1 = f.hom.1 ∘ₗ g.hom.1 := fun _ _ => rfl
  have hinv : (a⁻¹).hom.1 = c⁻¹ • LinearMap.id := by
    have h := hmul a⁻¹ a
    rw [inv_mul_cancel, ha, LinearMap.comp_smul, LinearMap.comp_id] at h
    rw [eq_inv_smul_iff₀ h0, ← h]
    rfl
  have key : ∀ N : ℤ, (a ^ N).hom.1 = c ^ N • LinearMap.id := fun N => by
    induction N using Int.induction_on with
    | zero =>
      rw [zpow_zero, zpow_zero, one_smul]
      rfl
    | succ N h =>
      rw [zpow_add_one, hmul, h, ha, zpow_add_one₀ h0, LinearMap.smul_comp, LinearMap.id_comp,
        smul_smul]
    | pred N h =>
      rw [zpow_sub_one, hmul, h, hinv, zpow_sub_one₀ h0, LinearMap.smul_comp, LinearMap.id_comp,
        smul_smul]
  ext p q
  have h : (Monodromy.scale θ N M V).1 (b.coord p ⊗ₜ[k] b q : Module.Dual k V.V ⊗[k] V.V) =
      (M V).1 (b.coord p ⊗ₜ[k] (a ^ N).hom.1 (b q)) := rfl
  refine h.trans ?_
  rw [key, LinearMap.smul_apply, TensorProduct.tmul_smul]
  exact map_smul (M V).1 _ _

end GraphPresentation

open GraphPresentation

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] {ι : Type*} {n : ι → Type} [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] {D : GaugeData (fun _ : Unit => H) n} {v κ : H}
  [BraidedCategory (FDRep ℂ H)] {θ : 𝟭 (FDRep ℂ H) ≅ 𝟭 (FDRep ℂ H)}
  [∀ X : FDRep ℂ H, (tensorLeft X).IsLeftAdjoint]

/-- **The monodromy around the cilium by matrices.**  In the setting of
`AGS.graphAlgebra_presentation` let `M p I` be the matrix at the irreducible representation `τ^I` of
the monodromy of the loop `p`, with entries in the graph algebra.  The loop around the cilium has
exactly one monodromy, and its matrix at `τ^I` is
`κ_I^(4g+m-1) [B_g, A_g⁻¹] ⋯ [B_1, A_1⁻¹] M_m ⋯ M_1`, where `[B, A⁻¹] = B A⁻¹ B⁻¹ A`. -/
theorem exists_isBoundaryMonodromy_eq_matrix (hD : IsSymmetry D v κ)
    (hβ : ∀ V W : FDRep ℂ H, (β_ V W).hom.1 =
      (TensorProduct.comm ℂ V.V W.V).toLinearMap ∘ₗ FDRep.tensorAction V W (D.rMatrix ()))
    (hθ : ∀ V : FDRep ℂ H, (θ.hom.app V).1 = V.ρ κ) (F : CoendAlgebra (FDRep ℂ H)) (g m : ℕ)
    {M : Loop g m → ∀ I, Matrix (n I) (n I) (Carrier (graphAlgebra F g m).X)}
    (hM : ∀ p I a b, M p I a b =
      (loopMonodromy θ (graphPattern g m) F p.position (object D I)).1
        ((LinearMap.proj a : Module.Dual ℂ (n I → ℂ)) ⊗ₜ[ℂ] (Pi.single b 1 : n I → ℂ))) :
    ∃ N, (∀ N', IsBoundaryMonodromy θ F g m N' ↔ N' = N) ∧
      ∀ I (c : ℂ), D.rep () I κ = algebraMap ℂ _ c → ∀ a b,
        (N (object D I)).1
          ((LinearMap.proj a : Module.Dual ℂ (n I → ℂ)) ⊗ₜ[ℂ] (Pi.single b 1 : n I → ℂ)) =
        (c ^ (4 * g + m - 1 : ℤ) •
          (((List.finRange g).reverse.map fun i => M (.B i) I * Ring.inverse (M (.A i) I) *
            Ring.inverse (M (.B i) I) * M (.A i) I).prod *
          ((List.finRange m).reverse.map fun ν => M (.M ν) I).prod)) a b := by
  have hr := hD.isRibbon hθ hβ
  let u := loopUnit θ (graphPattern g m) F
  let B : Fin g → (Monodromy (graphAlgebra F g m).X)ˣ :=
    fun i => u (Fin.castAdd m ⟨2 * i, by omega⟩)
  let A : Fin g → (Monodromy (graphAlgebra F g m).X)ˣ :=
    fun i => u (Fin.castAdd m ⟨2 * i + 1, by omega⟩)
  let T : Monodromy (graphAlgebra F g m).X :=
    ((List.finRange g).map fun i => B i * (A i)⁻¹ * (B i)⁻¹ * A i).prod.1 *
      ((List.finRange m).map fun j =>
        loopMonodromy θ (graphPattern g m) F (Fin.natAdd (2 * g) j)).prod
  refine ⟨Monodromy.scale θ ((4 * g + m : ℤ) - 1) T, fun N' => ⟨?_, ?_⟩, fun I c hc a b => ?_⟩
  · rintro ⟨-, B', A', hB, hA, rfl⟩
    obtain rfl : B' = B := funext fun i => Units.ext (hB i)
    obtain rfl : A' = A := funext fun i => Units.ext (hA i)
    rfl
  · rintro rfl
    exact ⟨hr, B, A, fun _ => rfl, fun _ => rfl, rfl⟩
  · let Φ := matrixHom (graphAlgebra F g m).X (object D I) (basis D I)
    have hs : ∀ b : n I, basis D I b = (Pi.single b 1 : n I → ℂ) := Pi.basisFun_apply ℂ (n I)
    have hp : ∀ a : n I, (basis D I).coord a = (LinearMap.proj a : Module.Dual ℂ (n I → ℂ)) :=
      fun a => LinearMap.ext fun x => Pi.basisFun_repr ℂ (n I) x a
    have hΦ : ∀ (N : Monodromy (graphAlgebra F g m).X) a b, (N (object D I)).1
        ((LinearMap.proj a : Module.Dual ℂ (n I → ℂ)) ⊗ₜ[ℂ] (Pi.single b 1 : n I → ℂ)) =
          Φ N a b := fun N a b => by
      rw [← hs, ← hp]
      rfl
    have hΦM : ∀ p, Φ (loopMonodromy θ (graphPattern g m) F p.position) = M p I := fun p =>
      Matrix.ext fun a b => (hΦ _ a b).symm.trans (hM p I a b).symm
    have hc' : (θ.hom.app (object D I)).1 = c • LinearMap.id := by
      rw [hθ]
      exact (congrArg Matrix.toLinAlgEquiv' hc).trans ((AlgEquiv.commutes _ _).trans
        (Algebra.algebraMap_eq_smul_one c))
    have h0 : c ≠ 0 := by
      rintro rfl
      have := hD.simple I
      refine id_nonzero (object D I) (FDRep.hom_ext ?_)
      have h : (θ.inv.app (object D I)).1 ∘ₗ (θ.hom.app (object D I)).1 = LinearMap.id :=
        congrArg Subtype.val (θ.hom_inv_id_app (object D I))
      rw [hc', zero_smul, LinearMap.comp_zero] at h
      exact h.symm
    rw [hΦ, matrixHom_scale h0 hc']
    have hu : ∀ x : (Monodromy (graphAlgebra F g m).X)ˣ, Φ (x⁻¹).1 = Ring.inverse (Φ x.1) :=
      fun x => (Ring.inverse_unit (Units.map Φ x)).symm
    refine congrArg (fun X : Matrix (n I) (n I) _ => (c ^ _ • X) a b)
      ((map_mul Φ _ _).trans (congrArg₂ (· * ·) ?_ ?_))
    · refine (map_list_prod (Φ.comp (Units.coeHom _)) _).trans ?_
      rw [List.finRange_reverse, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      have hB : Φ (B i).1 = M (.B i.rev) I := by
        rw [← hΦM (.B i.rev), Loop.position]
        simp only [Fin.rev_rev]
        rfl
      have hA : Φ (A i).1 = M (.A i.rev) I := by
        rw [← hΦM (.A i.rev), Loop.position]
        simp only [Fin.rev_rev]
        rfl
      change Φ ((B i).1 * ((A i)⁻¹).1 * ((B i)⁻¹).1 * (A i).1) = _
      rw [map_mul, map_mul, map_mul, hu, hu, hA, hB]
      rfl
    · rw [map_list_prod, List.finRange_reverse, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      rw [Function.comp_apply, Function.comp_apply, ← hΦM (.M i.rev), Loop.position]
      simp only [Fin.rev_rev]

end AGS

end
