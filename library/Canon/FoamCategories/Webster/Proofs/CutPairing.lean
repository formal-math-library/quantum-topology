/-
The lowest cycles of a cut resolution paired with a module of finite projective dimension.
-/
import Canon.FoamCategories.Webster.Proofs.PairingClass
import Canon.Lemmas.FloerLinks.Webster.TruncatedValue

/-!
# The lowest cycles of a cut resolution

Let `X` be a module of a block that has `Tor` only in the degree `t` against a module `M` with a
class. A resolution of `X` cut at `t` keeps, tensored with `M`, one row of cycles at `t`, and up
to the denominator of the class their graded dimension is the Euler characteristic
`(-1) ^ t` times the combination of the class at the graded dimensions of `X`, less the part of
`X ⊗ M` when `t` is positive.

## Main definitions

* `FloerLinks.Webster.cutCycles`: the graded parts of the cycles.

## Main results

* `FloerLinks.Webster.exists_cutSyzygies`
-/

noncomputable section

universe u v

open CategoryTheory Limits
open scoped ZeroObject

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

variable (M : Mod C Q D ls ν)

/-- Tensoring keeps right exactness. -/
theorem exact_tensorWith_map {X X' X'' : Mod C Q D ls ν} (f : X ⟶ X') (g : X' ⟶ X'')
    (hfg : Function.Exact (asRightLinear f) (asRightLinear g))
    (hg : Function.Surjective (asRightLinear g)) :
    Function.Exact (asRightLinear ((tensorWith (moduleBimodule M)).map f))
        (asRightLinear ((tensorWith (moduleBimodule M)).map g)) ∧
      Function.Surjective (asRightLinear ((tensorWith (moduleBimodule M)).map g)) := by
  refine ⟨fun y => ?_, fun y => ?_⟩
  · have h := BalancedTensorProduct.exact_map_left (N := (moduleBimodule M).carrier) hfg hg y
    exact ⟨fun hy => (h.1 ((tensorWith_map_apply _ g y).symm.trans hy)).imp fun x hx =>
        (tensorWith_map_apply _ f x).trans hx,
      fun ⟨x, hx⟩ => (tensorWith_map_apply _ g y).trans
        (h.2 ⟨x, (tensorWith_map_apply _ f x).symm.trans hx⟩)⟩
  · obtain ⟨x, hx⟩ := BalancedTensorProduct.map_surjective (N := (moduleBimodule M).carrier) hg
      (g := LinearMap.id) Function.surjective_id y
    exact ⟨x, (tensorWith_map_apply _ g x).trans hx⟩

/-- The parts of degree `j` of the cycles of a sequence tensored with `M`. -/
def cutCycles (Y : ℕ → Mod C Q D ls ν) (d : ∀ q, Y (q + 1) ⟶ Y q) (j : ℤ) :
    ∀ q, Submodule k (pieceSubspace C Q D (noLabels I) (noTriple I) j
      ((tensorWith (moduleBimodule M)).obj (Y q)))
  | 0 => ⊤
  | q + 1 => LinearMap.ker
      ((piece C Q D (noLabels I) (noTriple I) j).map
        ((tensorWith (moduleBimodule M)).map (d q))).hom

/-- **The lowest cycles of a cut resolution.** -/
theorem exists_cutSyzygies (e : QSeries) (c : StendhalTriple ls ν → QSeries)
    (hc : ∀ X, torAcyclicModules (moduleBimodule M) X →
      e * tensorPairing M X = ∑ u, c u * pieceSeries u X) :
    ∀ (t : ℕ) (X : Mod C Q D ls ν), (∀ n, n + 1 ≠ t → TorVanishes (TensorProductAlgebra Q ls ν)
        (asRightModule X).carrier n M.obj.carrier) →
      ∃ (Y : ℕ → Mod C Q D ls ν) (d : ∀ q, Y (q + 1) ⟶ Y q) (ε : Y 0 ⟶ X),
        Function.Surjective (asRightLinear ε) ∧
        Function.Exact (asRightLinear (d 0)) (asRightLinear ε) ∧
        (∀ q, Function.Exact (asRightLinear (d (q + 1))) (asRightLinear (d q))) ∧
        (∀ q, t < q → Subsingleton (asRightModule (Y q)).carrier) ∧
        (∀ q, q < t → Projective (Y q)) ∧
        ∃ Z : QSeries, (∀ j, (Module.finrank k (cutCycles M Y d j t) : ℤ) = QSeries.coeff Z j) ∧
          e * Z = (-1) ^ t * ((∑ u, c u * pieceSeries u X) -
            if t = 0 then 0 else e * tensorPairing M X) := by
  have hres : ∀ X : Mod C Q D ls ν, ∃ (P : Mod C Q D ls ν) (π : P ⟶ X), Projective P ∧
      Function.Injective (asRightLinear (kernel.ι π)) ∧
      Function.Exact (asRightLinear (kernel.ι π)) (asRightLinear π) ∧
      Function.Surjective (asRightLinear π) := fun X => by
    obtain ⟨b, hb⟩ := exists_grading_lower_bound C Q D ls ν
    obtain ⟨B, hB⟩ : ∃ B, IsLow C Q D ls ν B X := by
      obtain ⟨S, hS⟩ := @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _ X.obj X.property
      obtain ⟨B, hB⟩ := S.bddBelow
      refine ⟨B - 1, fun i hi => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_⟩
      rw [← hS x]
      exact Finset.sum_eq_zero fun m hm =>
        GradedModule.component_of_mem_ne X.obj.isInternal hx (by have := hB hm; omega)
    obtain ⟨P, π, hP, -, hπ⟩ := exists_cover_isLow C Q D ls ν hb X hB
    have hT : (ShortComplex.mk (kernel.ι π) π (kernel.condition π)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
    exact ⟨P, π, hP, functions_of_shortExact hT⟩
  obtain ⟨O, hO⟩ : ∃ O : Mod C Q D ls ν, IsZero O := ⟨0, isZero_zero _⟩
  have hOsub := subsingleton_asRightModule hO
  have hKtor : ∀ (t : ℕ) {X P : Mod C Q D ls ν} (π : P ⟶ X), Projective P →
      Function.Injective (asRightLinear (kernel.ι π)) →
      Function.Exact (asRightLinear (kernel.ι π)) (asRightLinear π) →
      Function.Surjective (asRightLinear π) →
      (∀ n, n + 1 ≠ t + 1 → TorVanishes (TensorProductAlgebra Q ls ν)
        (asRightModule X).carrier n M.obj.carrier) →
      ∀ n, n + 1 ≠ t → TorVanishes (TensorProductAlgebra Q ls ν)
        (asRightModule (kernel π)).carrier n M.obj.carrier := by
    intro t X P π hP hi hip hp hX n hn
    have := (projective_mod_iff C Q D ls ν P).1 hP
    have : Module.Projective (TensorProductAlgebra Q ls ν)ᵐᵒᵖ (asRightModule P).carrier :=
      projective_compHom_opComm (M := P.obj) (TensorProductAlgebra.flipHom Q ls)
        (TensorProductAlgebra.flip_flip Q ls)
    exact (torVanishes_succ_iff_left hi hip hp n).1 (hX (n + 1) (by omega))
  have hstep : ∀ {X P : Mod C Q D ls ν} (π : P ⟶ X), Projective P →
      Function.Injective (asRightLinear (kernel.ι π)) →
      Function.Exact (asRightLinear (kernel.ι π)) (asRightLinear π) →
      Function.Surjective (asRightLinear π) →
      (∑ u, c u * pieceSeries u (kernel π)) + (∑ u, c u * pieceSeries u X) =
        e * tensorPairing M P := by
    intro X P π hP hi hip hp
    rw [hc P (torAcyclicModules_of_projective _ P), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by
      rw [pieceSeries_of_exact u _ _ hi hip hp, mul_add]
  intro t
  induction t with
  | zero =>
    intro X hX
    refine ⟨fun q => Nat.rec X (fun _ _ => O) q, fun q => 0, 𝟙 X, fun x => ⟨x, rfl⟩,
      fun x => ⟨fun hx => ⟨0, (map_zero _).trans hx.symm⟩, ?_⟩,
      fun q x => ⟨fun _ => ⟨0, hOsub.elim _ _⟩, fun _ => rfl⟩,
      fun q hq => by cases q with
        | zero => omega
        | succ q => exact hOsub,
      fun q hq => by omega, tensorPairing M X, fun j => ?_, ?_⟩
    · rintro ⟨y, rfl⟩
      rfl
    · show (Module.finrank k (⊤ : Submodule k (pieceSubspace C Q D (noLabels I) (noTriple I) j
        ((tensorWith (moduleBimodule M)).obj X))) : ℤ) = _
      rw [finrank_top]
      rfl
    · rw [pow_zero, one_mul, if_pos rfl, sub_zero]
      exact hc X fun n => hX n (by omega)
  | succ t ih =>
    intro X hX
    obtain ⟨P, π, hP, hi, hip, hp⟩ := hres X
    have hK := hKtor t π hP hi hip hp hX
    cases t with
    | zero =>
      let Y : ℕ → Mod C Q D ls ν := fun q => Nat.rec P (fun q _ =>
        Nat.rec (kernel π) (fun _ _ => O) q) q
      let d : ∀ q, Y (q + 1) ⟶ Y q := fun q => match q with
        | 0 => kernel.ι π
        | _ + 1 => 0
      refine ⟨Y, d, π, hp, hip, fun q => ?_, fun q hq => ?_, fun q hq => ?_,
        tensorPairing M (kernel π) - tensorPairing M P + tensorPairing M X, fun j => ?_, ?_⟩
      · cases q with
        | zero =>
          intro x
          exact ⟨fun hx => ⟨0, (map_zero _).trans (hi (hx.trans (map_zero _).symm)).symm⟩,
            fun ⟨y, hy⟩ => hy ▸ map_zero _⟩
        | succ q => exact fun x => ⟨fun _ => ⟨0, hOsub.elim _ _⟩, fun _ => rfl⟩
      · match q, hq with
        | q + 2, _ => exact hOsub
      · obtain rfl : q = 0 := by omega
        exact hP
      · obtain ⟨h1, h2⟩ := exact_tensorWith_map M (kernel.ι π) π hip hp
        exact finrank_ker_piece_map (noTriple I) j _ _ h1 h2
      · have hKc := hc (kernel π) fun n => hK n (by omega)
        rw [if_neg (by omega)]
        linear_combination hKc + hstep π hP hi hip hp
    | succ t =>
      obtain ⟨YK, dK, εK, hε, hεd, hd, hz, hproj, Z, hZ, hZe⟩ := ih (kernel π) hK
      let Y : ℕ → Mod C Q D ls ν := fun q => Nat.rec P (fun q _ => YK q) q
      let d : ∀ q, Y (q + 1) ⟶ Y q := fun q => match q with
        | 0 => εK ≫ kernel.ι π
        | q + 1 => dK q
      refine ⟨Y, d, π, hp, fun x => ?_, fun q => ?_, fun q hq => ?_, fun q hq => ?_, Z,
        fun j => hZ j, ?_⟩
      · refine (hip x).trans ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, hy⟩ => ⟨asRightLinear εK y, hy⟩⟩
        obtain ⟨z, rfl⟩ := hε y
        exact ⟨z, hy⟩
      · cases q with
        | zero =>
          intro x
          exact ⟨fun hx => (hεd x).1 (hi (hx.trans (map_zero _).symm)),
            fun hx => (congrArg (asRightLinear (kernel.ι π)) ((hεd x).2 hx)).trans (map_zero _)⟩
        | succ q => exact hd q
      · match q, hq with
        | q + 1, h => exact hz q (by omega)
      · match q, hq with
        | 0, _ => exact hP
        | q + 1, h => exact hproj q (by omega)
      · have hinj : Function.Injective (BalancedTensorProduct.map (asRightLinear (kernel.ι π))
            (LinearMap.id : (moduleBimodule M).carrier →ₗ[TensorProductAlgebra Q ls ν] _)) :=
          injective_map_of_torOneVanishes hi hip hp (hX 0 (by omega))
        have hadd := tensorPairing_of_exact M (kernel.ι π) π hip hp hinj
        rw [hZe, if_neg (by omega), if_neg (by omega)]
        have hs := hstep π hP hi hip hp
        rw [hadd] at hs
        rw [pow_succ _ (t + 1)]
        linear_combination (-1) ^ (t + 1) * hs

end FloerLinks.Webster

end
