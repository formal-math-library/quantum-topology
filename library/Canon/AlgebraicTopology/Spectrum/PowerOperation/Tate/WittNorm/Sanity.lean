import Canon.AlgebraicTopology.Spectrum.PowerOperation.Tate.WittNorm
import Canon.AlgebraicTopology.Spectrum.PowerOperation.Tate.Sanity
import Canon.AlgebraicTopology.Spectrum.SmashProduct
import Canon.Lemmas.ComplementaryLemmas.InducedTuple.NormFrobenius
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.RingTheory.WittVector.Complete

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  OnePoint

namespace PowerOperationTate.Sanity

section Witt

private theorem smodEq_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (p n : ℕ)
    (x y : M) : x ≡ y [SMOD (Ideal.span {(p : R)} ^ n • ⊤ : Submodule R M)] ↔
      ∃ z, p ^ n • z = x - y := by
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp [← Nat.cast_smul_eq_nsmul R]

private theorem isAdicComplete_of_addEquiv {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] (p : ℕ) (e : M ≃+ N)
    (h : IsAdicComplete (Ideal.span {(p : S)}) N) : IsAdicComplete (Ideal.span {(p : R)}) M := by
  have he (n : ℕ) (x y : M) : x ≡ y [SMOD (Ideal.span {(p : R)} ^ n • ⊤ : Submodule R M)] ↔
      e x ≡ e y [SMOD (Ideal.span {(p : S)} ^ n • ⊤ : Submodule S N)] := by
    rw [smodEq_iff, smodEq_iff, ← e.exists_congr_right]
    simp [← map_nsmul, ← map_sub]
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · refine e.map_eq_zero_iff.1 (IsHausdorff.haus h.toIsHausdorff _ fun n => ?_)
    rw [← map_zero e]
    exact (he n x 0).1 (hx n)
  · obtain ⟨L, hL⟩ := IsPrecomplete.prec h.toIsPrecomplete (f := fun n => e (f n))
      fun {m n} hmn => (he m _ _).1 (hf hmn)
    exact ⟨e.symm L, fun n => (he n _ _).2 (by rw [e.apply_symm_apply]; exact hL n)⟩

variable (p : ℕ) [Fact p.Prime]

open TensorProduct in
/-- For `n = 1` the unit `S_p^∧ → S_{W(F_p)}` is an isomorphism on every `πₖ`: bijective
on `π₀`, and on `π_{k+1}` the map `[γ] ↦ [unit ∘ γ]`, which is `m ↦ tensorMap k (m ⊗ 1)`
(`tensorMap_tmul`), is bijective (`S_{W(F_p)} = S_p^∧`). -/
theorem sphericalWitt_one_pi0_bijective {P : Operad.EInfinityPair.{u}} {S : EInfinityRingSpace P}
    (F : EInfinityRingSpace.SphericalWittVectors p 1 S) :
    Function.Bijective F.flat.φ.hom ∧ ∀ n, letI := F.flat.φ.hom.toAlgebra
      Function.Bijective fun m : F.flat.M n |>.mod => F.flat.tensorMap n (m ⊗ₜ 1) := by
  have hφ : Function.Bijective F.flat.φ.hom := by
    have : ⇑F.flat.φ.hom = F.pi0.symm ∘ EInfinityRingSpace.padicToWitt p 1 ∘ F.pi0Sphere :=
      funext fun a => F.pi0.injective (by simp [F.pi0_unit])
    rw [this]
    exact F.pi0.symm.bijective.comp ((padicToWitt_one_bijective p).comp F.pi0Sphere.bijective)
  refine ⟨hφ, fun n => ?_⟩
  let := F.flat.φ.hom.toAlgebra
  let e : F.flat.R.ring ≃ₐ[F.flat.R.ring] F.flat.S.ring :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) hφ
  let τ : (F.flat.M n).mod ≃ₗ[F.flat.R.ring] (F.flat.M n).mod ⊗[F.flat.R.ring] F.flat.S.ring :=
    (TensorProduct.rid _ _).symm.trans (TensorProduct.congr (LinearEquiv.refl _ _) e.toLinearEquiv)
  have hτ : ∀ m, τ m = m ⊗ₜ 1 := fun m => by
    simp only [LinearEquiv.trans_apply, rid_symm_apply, congr_tmul, LinearEquiv.refl_apply,
      AlgEquiv.toLinearEquiv_apply, map_one, τ, e]
  have : (fun m : (F.flat.M n).mod => F.flat.tensorMap n (m ⊗ₜ 1)) = F.flat.tensorMap n ∘ τ :=
    funext fun m => by rw [Function.comp_apply, hτ]
  rw [this]
  exact (F.flat.bijective n).comp τ.bijective

open TensorProduct in
/-- The homotopy groups of `S_p^∧` are `p`-complete. So no ring space with `π₀ = ℤ_p` and
`π₂ = ℚ_p` takes its place. -/
theorem sphericalWitt_one_isAdicComplete {P : Operad.EInfinityPair.{u}} {S : EInfinityRingSpace P}
    (F : EInfinityRingSpace.SphericalWittVectors p 1 S) (n : ℕ) :
    IsAdicComplete (Ideal.span {(p : F.flat.R.ring)}) (F.flat.M n).mod :=
  letI := F.flat.φ.hom.toAlgebra
  isAdicComplete_of_addEquiv p (AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun m : (F.flat.M n).mod => F.flat.tensorMap n (m ⊗ₜ 1)) fun m m' => by
      rw [add_tmul, map_add]) ((sphericalWitt_one_pi0_bijective p F).2 n)) (F.isPComplete.2 n)

end Witt

section WittDegenerate

open scoped BigOperators Topology Topology.Homotopy
open unitInterval EInfinityRingSpace ComplementaryLemmas

/-- Degenerate: `S_{W(F_2)}` at `n = 1` over the discrete `Hℤ_2` (not the sphere `S_2^∧`): the
unit `ℤ_2 → W(F_2)` is an isomorphism, so the extension is trivial; all higher homotopy is `0`. -/
noncomputable def sphericalWittDegenerate :
    EInfinityRingSpace.SphericalWittVectors 2 1 (ofCommRing treePair ℤ_[2]) where
  ring := ofCommRing treePair (WittVector 2 (GaloisField 2 1))
  unit := ringHomHom (EInfinityRingSpace.padicToWitt 2 1)
  flat :=
    { R := discretePi0Ring ℤ_[2]
      S := discretePi0Ring (WittVector 2 (GaloisField 2 1))
      φ := CommRingCat.ofHom (EInfinityRingSpace.padicToWitt 2 1)
      φ_mk _ := rfl
      flat := RingHom.Flat.of_bijective (padicToWitt_one_bijective 2)
      M := discreteHomotopyModule ℤ_[2]
      N := discreteHomotopyModule (WittVector 2 (GaloisField 2 1))
      tensorMap _ := 0
      tensorMap_tmul _ _ _ _ _ := Subsingleton.elim _ _
      bijective _ := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩ }
  etale := RingHom.Etale.of_bijective (padicToWitt_one_bijective 2)
  pi0Sphere := RingEquiv.refl _
  pi0 := RingEquiv.refl _
  pi0_unit _ := rfl
  isPComplete := ⟨WittVector.isAdicCompleteIdealSpanP, fun _ => inferInstance⟩

end WittDegenerate

section Norm

private theorem const_app_vertex' {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (Opposite.op ⦋0⦌) x = y := by
  have key : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Y.map f.op y = y := fun f ↦ by
    rw [Subsingleton.elim f (𝟙 _)]; simp
  exact key _

private theorem evalAt_app_vertex' {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) (k : C _⦋0⦌) :
    (SSet.evalAt D k).app (Opposite.op ⦋0⦌) F = (SSet.homOfVertex F).app (Opposite.op ⦋0⦌) k := by
  have h : SSet.homOfVertex F = lift (𝟙 C) (SSet.const F) ≫ (ihom.ev C).app D := by
    rw [SSet.homOfVertex, uncurry_eq, lift_whiskerLeft_assoc]
    congr 2
  rw [h]
  change ((ihom.ev C).app D).app _ ((SSet.const k).app _ F, F) =
    ((ihom.ev C).app D).app _ (k, (SSet.const F).app _ k)
  rw [const_app_vertex', const_app_vertex']

private theorem homOfVertex_diagramVertex' {K X : SSet.{u}} (p : K ⟶ X) :
    SSet.homOfVertex (SSet.diagramVertex p) = p := by
  unfold SSet.homOfVertex SSet.diagramVertex
  simp

variable {O : SSet.{u}} {q : O ⟶ SSet.finPointedNerve.{u}}
  [(SSet.underlyingCategory q).Quasicategory] {p : ℕ}
  {H : SSet.LocalSystemHomology (nerve (SingleObj (CategoryTheory.FinPointed.cyclicGroup.{u} p)))
    (SSet.underlyingQCat q)}
  {T : SSet.PFoldTateConstruction q p H}
  {Δp : ((ihom (SSet.underlyingCategory q)).obj (SSet.underlyingCategory q)) _⦋1⦌}
  {R : (SSet.underlyingCategory q) _⦋0⦌}

/-- Characterisation: `φ̃_p` lands in `R^{tC_p}` for the given action on `R` (not the trivial
one). -/
theorem normFrobenius_target (F : SSet.NormFrobenius T Δp R) :
    SSet.faceOf 0 F.frobenius = (SSet.homOfVertex (SSet.faceOf 0 T.can)).app _ F.action := by
  have h := SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) F.composite
  calc SSet.faceOf 0 F.frobenius = SSet.faceOf 0 (SSet.faceOf 0 F.composite) := h.symm
    _ = SSet.faceOf 0 ((SSet.homOfVertex (SSet.faceOf 0 T.can)).app _ F.norm) := by
        rw [F.composite_norm]
    _ = (SSet.homOfVertex (SSet.faceOf 0 T.can)).app _ (SSet.faceOf 0 F.norm) :=
        (SSet.δ_naturality_apply (SSet.homOfVertex (SSet.faceOf 0 T.can)) 0 F.norm).symm
    _ = _ := congrArg ((SSet.homOfVertex (SSet.faceOf 0 T.can)).app _) F.norm_tgt

/-- Characterisation: `φ̃_p` starts at `R` (the Tate diagonal has source the identity functor). -/
theorem normFrobenius_source (F : SSet.NormFrobenius T Δp R) : SSet.faceOf 1 F.frobenius = R := by
  have h := SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl F.composite
  calc SSet.faceOf 1 F.frobenius = SSet.faceOf 1 (SSet.faceOf 2 F.composite) := h.symm
    _ = SSet.faceOf 1 ((SSet.evalAt _ R).app _ Δp) := by rw [F.composite_diagonal]
    _ = (SSet.evalAt _ R).app _ (SSet.faceOf 1 Δp) :=
        (SSet.δ_naturality_apply (SSet.evalAt _ R) 1 Δp).symm
    _ = (SSet.evalAt _ R).app _ (SSet.diagramVertex (𝟙 _)) :=
        congrArg ((SSet.evalAt _ R).app _) F.isTateDiagonal.1
    _ = R := by rw [evalAt_app_vertex', homOfVertex_diagramVertex']; rfl

/-- Real example: every `E∞`-ring `A` with an action of `C_p` has a norm map and a Frobenius, for
every Tate construction and Tate diagonal. -/
theorem exists_normFrobenius (hΔ : SSet.IsTateDiagonal T Δp)
    (A : nerve (SingleObj (CategoryTheory.FinPointed.cyclicGroup.{u} p)) ⟶
      (SSet.operadAlgebras (𝟙 SSet.finPointedNerve.{u}) q : SSet.{u})) :
    ∃ F : SSet.NormFrobenius T Δp (ComplementaryLemmas.InducedTuple.underlying A), F.ring.algebra = A :=
  ComplementaryLemmas.InducedTuple.exists_normFrobenius hΔ A

/-- Characterisation: the `E∞`-ring with its action determines the norm map up to homotopy. -/
theorem normFrobenius_norm_unique (F F' : SSet.NormFrobenius T Δp R)
    (h : F.ring.algebra = F'.ring.algebra) :
    ∃ K, SSet.faceOf 2 K = F.norm ∧ SSet.faceOf 1 K = F'.norm ∧ SSet.faceOf 0 K =
      ((ihom (nerve (SingleObj (CategoryTheory.FinPointed.cyclicGroup.{u} p)))).obj
        (SSet.underlyingCategory q)).σ 0 F.action :=
  ComplementaryLemmas.InducedTuple.exists_homotopy_norm F F' h

/-- Characterisation: the `E∞`-ring with its action determines the Frobenius up to homotopy. -/
theorem normFrobenius_frobenius_unique (F F' : SSet.NormFrobenius T Δp R)
    (h : F.ring.algebra = F'.ring.algebra) :
    ∃ K, SSet.faceOf 2 K = F.frobenius ∧ SSet.faceOf 1 K = F'.frobenius ∧
      SSet.faceOf 0 K = (SSet.underlyingCategory q).σ 0 (SSet.faceOf 0 F.frobenius) :=
  ComplementaryLemmas.InducedTuple.exists_homotopy_frobenius F F' h

end Norm

end PowerOperationTate.Sanity

