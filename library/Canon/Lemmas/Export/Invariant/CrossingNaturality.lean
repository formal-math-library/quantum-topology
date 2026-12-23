import Canon.Lemmas.Export.Invariant.CrossingBaseChange
import Canon.Lemmas.Tilting.Ribbon.Naturality
import Canon.Lemmas.YangBaxter.PartialTrace

/-!
# Naturality of the crossing over a ring, and the partial trace through a retract

The crossing commutes with the homomorphisms of modules with finite data over every commutative
ring. A partial trace closed through a retract `U` of `W` is computed on `U`.

## Main results

* `Export.crossingMap_comp_map`: naturality.
* `Export.partialTraceRight_retract`: a scalar partial trace of retracts.
-/

noncomputable section

open TensorProduct Module QuantumGroup QuantumGroup.RestrictedUq YangBaxter

namespace Export

section Naturality

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ} {U W : Type*}
  [AddCommGroup U] [Module B U] [AddCommGroup W] [Module B W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B U}
  {σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W}

/-- The crossing of modules of type one with finite data commutes with homomorphisms. -/
theorem crossingMap_comp_map {f : U →ₗ[B] W} (hf : Hopf.IsRepHom ρ σ f) (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) {N : ℕ}
    (hNρ : ∀ i t, N ≤ t → ρ (E (RootDatum.rootLattice C) B ζ i t) = 0 ∧
      ρ (F (RootDatum.rootLattice C) B ζ i t) = 0)
    (hNσ : ∀ i t, N ≤ t → σ (E (RootDatum.rootLattice C) B ζ i t) = 0 ∧
      σ (F (RootDatum.rootLattice C) B ζ i t) = 0)
    (hfρ : (Function.support (weightProj ρ)).Finite)
    (hfσ : (Function.support (weightProj σ)).Finite)
    (χ : (I → ℤ) → (I → ℤ) → B) (v : I → Bˣ) (w : List I) :
    crossingMap χ v σ σ w ∘ₗ TensorProduct.map f f =
      TensorProduct.map f f ∘ₗ crossingMap χ v ρ ρ w := by
  classical
  have hP : ∀ x, (weightProj ρ x, weightProj σ x) ∈ intertwiningPairs f := by
    intro x
    refine LinearMap.ext fun u => hρ.induction
      (p := fun u => f (weightProj ρ x u) = weightProj σ x (f u))
      (by simp only [map_zero]) (fun a b ha hb => by simp only [map_add, ha, hb]) (fun y u hu => ?_)
      u
    rw [hρ.weightProj_apply_eq_ite hu x,
      hσ.weightProj_apply_eq_ite (map_weightSpace_le hf y ⟨u, hu, rfl⟩) x]
    split_ifs
    · rfl
    · rw [map_zero]
  have hdata : IsRelatedData (intertwiningPairs f)
      (fun i n => ρ (E (RootDatum.rootLattice C) B ζ i n))
      (fun i n => ρ (F (RootDatum.rootLattice C) B ζ i n)) (weightProj ρ)
      (fun i n => σ (E (RootDatum.rootLattice C) B ζ i n))
      (fun i n => σ (F (RootDatum.rootLattice C) B ζ i n)) (weightProj σ) :=
    { e_mem := fun i n => hf _
      f_mem := fun i n => hf _
      proj_mem := hP
      exists_bound := ⟨N, fun i n hn => ⟨hNρ i n hn, hNσ i n hn⟩⟩
      finite_support := hfρ
      finite_support' := hfσ }
  obtain ⟨z, hz⟩ := rMatrixFormula_mem_range_pairTensor hdata hdata χ v w
  have key : ∀ z : ↥(intertwiningPairs f) ⊗[B] ↥(intertwiningPairs f),
      TensorProduct.map f f ∘ₗ Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
          (pairTensor (intertwiningPairs f) (intertwiningPairs f) z).1 =
        Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
          (pairTensor (intertwiningPairs f) (intertwiningPairs f) z).2 ∘ₗ
            TensorProduct.map f f := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      change TensorProduct.map f f ∘ₗ TensorProduct.map p.1.1 q.1.1 =
        TensorProduct.map p.1.2 q.1.2 ∘ₗ TensorProduct.map f f
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, mem_intertwiningPairs.1 p.2,
        mem_intertwiningPairs.1 q.2]
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, Prod.fst_add, Prod.snd_add, map_add, map_add, LinearMap.comp_add,
        LinearMap.add_comp, h₁, h₂]
  have hR := key z
  rw [show pairTensor (intertwiningPairs f) (intertwiningPairs f) z = (_, _) from hz] at hR
  rw [crossingMap, crossingMap, LinearMap.comp_assoc, ← hR, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc]
  congr 1
  exact TensorProduct.ext' fun u u' => rfl

end Naturality

section Retract

variable {k : Type*} [CommRing k] {U W : Type*} [AddCommGroup U] [Module k U] [Module.Free k U]
  [Module.Finite k U] [AddCommGroup W] [Module k W] [Module.Free k W] [Module.Finite k W]
  {f : U →ₗ[k] W} {h : W →ₗ[k] U}

/-- Maps on the closed factor may be carried around the partial trace, also from another module. -/
theorem partialTraceRight_lTensor_comp {V : Type*} [AddCommGroup V] [Module k V] [Module.Free k V]
    [Module.Finite k V] (X : Module.End k (U ⊗[k] W)) (g : V →ₗ[k] W) (g' : W →ₗ[k] V) :
    partialTraceRight k U W (X ∘ₗ LinearMap.lTensor U (g ∘ₗ g')) =
      partialTraceRight k U V (LinearMap.lTensor U g' ∘ₗ X ∘ₗ LinearMap.lTensor U g) := by
  induction X using end_tensor_induction with
  | hmap a b =>
    rw [show TensorProduct.map a b ∘ₗ LinearMap.lTensor U (g ∘ₗ g') =
        TensorProduct.map a (b ∘ₗ g ∘ₗ g') from TensorProduct.ext' fun _ _ => rfl,
      show LinearMap.lTensor U g' ∘ₗ TensorProduct.map a b ∘ₗ LinearMap.lTensor U g =
        TensorProduct.map a (g' ∘ₗ b ∘ₗ g) from TensorProduct.ext' fun _ _ => rfl,
      partialTraceRight_map, partialTraceRight_map, ← LinearMap.comp_assoc,
      LinearMap.trace_comp_comm' g' (b ∘ₗ g)]
  | hadd X Y hX hY =>
    simp only [LinearMap.add_comp, LinearMap.comp_add, map_add, hX, hY]

/-- Maps on the factor that is kept pass out of the partial trace, also between two modules. -/
theorem partialTraceRight_map_comp {V : Type*} [AddCommGroup V] [Module k V] [Module.Free k V]
    [Module.Finite k V] (Y : Module.End k (U ⊗[k] V)) :
    partialTraceRight k W V (TensorProduct.map f LinearMap.id ∘ₗ Y ∘ₗ
        TensorProduct.map h LinearMap.id) =
      f ∘ₗ partialTraceRight k U V Y ∘ₗ h := by
  induction Y using end_tensor_induction with
  | hmap a b =>
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, partialTraceRight_map,
      partialTraceRight_map, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp,
      LinearMap.comp_id]
  | hadd X Y hX hY =>
    simp only [LinearMap.add_comp, LinearMap.comp_add, map_add, hX, hY]

/-- **The partial trace through two retracts.** If `f ⊗ f'` intertwines `Y` with `X` and `h`, `h'`
are retractions of `f`, `f'`, a scalar partial trace `θ` of `Y` through `G'` is one of `X` through
`f' G' h'` on the image of `f`. -/
theorem partialTraceRight_retract {U' : Type*} [AddCommGroup U'] [Module k U'] [Module.Free k U']
    [Module.Finite k U'] {f' : U' →ₗ[k] W} {h' : W →ₗ[k] U'} (hfh : h ∘ₗ f = LinearMap.id)
    (hfh' : h' ∘ₗ f' = LinearMap.id) {X : Module.End k (W ⊗[k] W)} {Y : Module.End k (U ⊗[k] U')}
    (hXY : X ∘ₗ TensorProduct.map f f' = TensorProduct.map f f' ∘ₗ Y) (G : Module.End k U)
    (G' : Module.End k U') {θ : k}
    (hY : partialTraceRight k U U' (Y ∘ₗ LinearMap.lTensor U G') = θ • 1) :
    partialTraceRight k W W (X ∘ₗ LinearMap.lTensor W (f' ∘ₗ G' ∘ₗ h')) * (f ∘ₗ G ∘ₗ h) =
      θ • (f ∘ₗ G ∘ₗ h) := by
  have h1 : f ∘ₗ G ∘ₗ h = (f ∘ₗ h) ∘ₗ (f ∘ₗ G ∘ₗ h) := by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (G ∘ₗ h) f h, hfh, LinearMap.id_comp]
  have h2 : partialTraceRight k W W (X ∘ₗ LinearMap.lTensor W (f' ∘ₗ G' ∘ₗ h')) * (f ∘ₗ h) =
      θ • (f ∘ₗ h) := by
    rw [← partialTraceRight_mul_rTensor, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      LinearMap.lTensor_comp_rTensor,
      show TensorProduct.map (f ∘ₗ h) (f' ∘ₗ G' ∘ₗ h') =
        LinearMap.rTensor W (f ∘ₗ h) ∘ₗ LinearMap.lTensor W (f' ∘ₗ G' ∘ₗ h') from
        (LinearMap.rTensor_comp_lTensor ..).symm,
      ← LinearMap.comp_assoc, partialTraceRight_lTensor_comp (X ∘ₗ LinearMap.rTensor W (f ∘ₗ h))]
    have h3 : LinearMap.lTensor W (G' ∘ₗ h') ∘ₗ (X ∘ₗ LinearMap.rTensor W (f ∘ₗ h)) ∘ₗ
        LinearMap.lTensor W f' =
        TensorProduct.map f LinearMap.id ∘ₗ (LinearMap.lTensor U G' ∘ₗ Y) ∘ₗ
          TensorProduct.map h LinearMap.id := by
      rw [LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor,
        show TensorProduct.map (f ∘ₗ h) f' =
          TensorProduct.map f f' ∘ₗ TensorProduct.map h LinearMap.id by
          rw [← TensorProduct.map_comp, LinearMap.comp_id],
        ← LinearMap.comp_assoc _ _ X, hXY, LinearMap.comp_assoc, ← LinearMap.comp_assoc _
          (TensorProduct.map f f') (LinearMap.lTensor W (G' ∘ₗ h')),
        LinearMap.lTensor_comp_map, show (G' ∘ₗ h') ∘ₗ f' = G' by
          rw [LinearMap.comp_assoc, hfh', LinearMap.comp_id],
        show TensorProduct.map f G' = TensorProduct.map f LinearMap.id ∘ₗ LinearMap.lTensor U G' by
          rw [LinearMap.lTensor, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]]
      simp only [LinearMap.comp_assoc]
    rw [h3, partialTraceRight_map_comp, ← Module.End.mul_eq_comp,
      partialTraceRight_lTensor_mul_comm, Module.End.mul_eq_comp, hY, LinearMap.smul_comp,
      LinearMap.comp_smul, show (1 : Module.End k U) ∘ₗ h = h from LinearMap.id_comp h]
  generalize hQ : partialTraceRight k W W (X ∘ₗ LinearMap.lTensor W (f' ∘ₗ G' ∘ₗ h')) = Q at h2 ⊢
  rw [h1, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp Q, h2,
    LinearMap.smul_comp]

end Retract

end Export
