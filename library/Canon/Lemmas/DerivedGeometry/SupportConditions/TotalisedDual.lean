import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.ConeResolution
import Canon.Lemmas.DerivedGeometry.SupportConditions.HomogeneousSubmodule
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulDualExact

/-!
# Koszul duals of complexes of graded modules

A graded module with a further linear differential of degree `-1` has a Koszul dual: the families
with both differentials, the second with the sign of the parity.  It is exact in the module, and if
the second differential lowers a finite filtration by homogeneous submodules it is built from the
Koszul duals of the quotients.

## Main results

* `DerivedGeometry.SupportConditions.PolyGrading.totalisedDual`, with `totalisedDualMap`;
* `DerivedGeometry.SupportConditions.PolyGrading.prop_totalisedDual_of_filtration`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.SupportConditions.PolyGrading

variable {C : Type u} [CommRing C] {n : ℕ}

section Twist

variable {N : Type u} [AddCommGroup N] [Module (MvPolynomial (Fin n) C) N]

/-- A linear map on the values of families, with the sign of the parity of the index. -/
noncomputable def parityMap (δ : N →ₗ[MvPolynomial (Fin n) C] N) :
    Module.End (MvPolynomial (Fin n) C) (Finset (Fin n) → N) :=
  LinearMap.pi fun s => ((-1 : MvPolynomial (Fin n) C) ^ s.card) • δ ∘ₗ LinearMap.proj s

theorem parityMap_apply (δ : N →ₗ[MvPolynomial (Fin n) C] N) (η : Finset (Fin n) → N)
    (s : Finset (Fin n)) :
    parityMap δ η s = ((-1 : MvPolynomial (Fin n) C) ^ s.card) • δ (η s) :=
  rfl

theorem parityMap_familyContract (δ : N →ₗ[MvPolynomial (Fin n) C] N) (i : Fin n)
    (η : Finset (Fin n) → N) :
    parityMap δ (familyContract (MvPolynomial (Fin n) C) N i η) +
      familyContract (MvPolynomial (Fin n) C) N i (parityMap δ η) = 0 := by
  funext s
  simp only [Pi.add_apply, Pi.zero_apply, parityMap_apply, familyContract_apply]
  split_ifs with h
  · rw [map_zero, smul_zero, add_zero]
  · rw [map_smul, Finset.card_insert_of_notMem h, pow_succ, mul_neg_one, neg_smul, smul_neg,
      smul_comm (koszulSign _ i s), add_neg_cancel]

end Twist

variable {N : Type u} [AddCommGroup N] [Module C N] [Module (MvPolynomial (Fin n) C) N]
  [IsScalarTower C (MvPolynomial (Fin n) C) N] (G : PolyGrading C n N)
  (δ : N →ₗ[MvPolynomial (Fin n) C] N)

/-- The differential `∑ xᵢ cᵢ` together with the further one. -/
noncomputable def totalisedD : Module.End C (Finset (Fin n) → N) :=
  differential C n N + (parityMap δ).restrictScalars C

theorem totalisedD_apply (η : Finset (Fin n) → N) :
    totalisedD δ η = differential C n N η + parityMap δ η :=
  rfl

/-- The further differential anticommutes with the first. -/
theorem parityMap_differential (η : Finset (Fin n) → N) :
    parityMap δ (differential C n N η) + differential C n N (parityMap δ η) = 0 := by
  rw [differential_apply, differential_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, ← smul_add, parityMap_familyContract, smul_zero]

variable (hδ : ∀ m, ∀ v ∈ G.piece m, δ v ∈ G.piece (m - 1)) (hδδ : ∀ v, δ (δ v) = 0)

/-- The families with both differentials. -/
noncomputable def totalisedAction : ExteriorAction C (Fin n → C) (Finset (Fin n) → N) where
  deg d := (G.familyPiece d).toAddSubgroup
  isInternal := G.isInternal_familyPiece
  smul_mem c _ hx := Submodule.smul_mem _ c hx
  γ := vectorAction C n N
  γ_sq := G.exteriorAction.γ_sq
  γ_mem v _ hx := G.exteriorAction.γ_mem v hx
  d := totalisedD δ
  d_mem {m x} hx := by
    refine add_mem (G.differential_mem hx) (fun s => ?_)
    rw [LinearMap.restrictScalars_apply, parityMap_apply]
    have h : δ (x s) ∈ G.piece (m - 1 + s.card) := by
      rw [show m - 1 + (s.card : ℤ) = m + s.card - 1 by ring]
      exact hδ _ _ (hx s)
    rcases neg_one_pow_eq_or (MvPolynomial (Fin n) C) s.card with e | e
    · rw [e, one_smul]; exact h
    · rw [e, neg_smul, one_smul]; exact neg_mem h
  d_d η := by
    have e₁ : differential C n N (differential C n N η) = 0 := G.exteriorAction.d_d η
    have e₂ : parityMap δ (parityMap δ η) = 0 := funext fun s => by
      rw [parityMap_apply, parityMap_apply, map_smul, hδδ, smul_zero, smul_zero]
      rfl
    rw [totalisedD_apply, totalisedD_apply, map_add, map_add, e₁, e₂, zero_add, add_zero,
      add_comm, parityMap_differential]
  d_γ v η := by
    have e : parityMap δ (vectorAction C n N v η) + vectorAction C n N v (parityMap δ η) = 0 := by
      rw [vectorAction_apply, vectorAction_apply, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) C) (v i)
          (familyContract (MvPolynomial (Fin n) C) N i η),
        ← IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) C) (v i)
          (familyContract (MvPolynomial (Fin n) C) N i (parityMap δ η)),
        map_smul, ← smul_add, parityMap_familyContract, smul_zero]
    rw [totalisedD_apply, totalisedD_apply, map_add, add_add_add_comm, e, add_zero]
    exact G.exteriorAction.d_γ v η

/-- The Koszul dual of a graded module with a further differential. -/
noncomputable abbrev totalisedDual (k : Type u) [CommRing k] [Algebra k C] :
    DGModule (exteriorDG k C (Fin n → C)).obj :=
  (G.totalisedAction δ hδ hδδ).toDGModule k

variable (k : Type u) [CommRing k] [Algebra k C] {N' : Type u} [AddCommGroup N'] [Module C N']
  [Module (MvPolynomial (Fin n) C) N'] [IsScalarTower C (MvPolynomial (Fin n) C) N']
  {G' : PolyGrading C n N'} {δ' : N' →ₗ[MvPolynomial (Fin n) C] N'}
  {hδ' : ∀ m, ∀ v ∈ G'.piece m, δ' v ∈ G'.piece (m - 1)} {hδδ' : ∀ v, δ' (δ' v) = 0}

/-- A map commuting with the further differentials gives a map of Koszul duals. -/
noncomputable def totalisedDualMap (φ : N →ₗ[MvPolynomial (Fin n) C] N')
    (hφ : ∀ m, ∀ v ∈ G.piece m, φ v ∈ G'.piece m) (hc : ∀ v, φ (δ v) = δ' (φ v)) :
    G.totalisedDual δ hδ hδδ k ⟶ G'.totalisedDual δ' hδ' hδδ' k :=
  ExteriorAction.homOfLinearMap k ((φ.compLeft (Finset (Fin n))).restrictScalars C)
    (fun hx => compLeft_mem G φ hφ hx)
    (fun η => by
      show φ.compLeft _ (totalisedD δ η) = totalisedD δ' (φ.compLeft _ η)
      rw [totalisedD_apply, totalisedD_apply, map_add, (compLeft_differential_vectorAction φ η 0).1]
      congr 1
      funext s
      simp only [LinearMap.compLeft_apply, Function.comp_apply, parityMap_apply, map_smul, hc])
    (fun v η => (compLeft_differential_vectorAction φ η v).2)

theorem totalisedDualMap_apply (φ : N →ₗ[MvPolynomial (Fin n) C] N')
    (hφ : ∀ m, ∀ v ∈ G.piece m, φ v ∈ G'.piece m) (hc : ∀ v, φ (δ v) = δ' (φ v))
    (η : Finset (Fin n) → N) :
    (G.totalisedDualMap (hδ := hδ) (hδδ := hδδ) (hδ' := hδ') (hδδ' := hδδ') δ k φ hφ hc).toLinearMap
      η = fun s => φ (η s) :=
  rfl

/-- Without a further differential this is the Koszul dual. -/
theorem exists_quasiIso_totalisedDual_of_eq_zero (h : δ = 0) :
    ∃ e : G.totalisedDual δ hδ hδδ k ⟶ G.koszulDual k,
      DGModule.quasiIsomorphisms _ e := by
  refine ⟨ExteriorAction.homOfLinearMap k LinearMap.id (fun hx => hx) (fun η => ?_)
    (fun _ _ => rfl), DGModule.quasiIsomorphisms_of_bijective Function.bijective_id
      fun m y hy => ⟨y, hy, rfl⟩⟩
  show differential C n N η + parityMap δ η = differential C n N η
  rw [add_eq_left]
  funext s
  rw [parityMap_apply, h, LinearMap.zero_apply, smul_zero]
  rfl

section Filtration

variable {k} {R : CommDGAlgCat.{u} k} (ρ : R.obj ⟶ (exteriorDG k C (Fin n → C)).obj)
  {Q : SemifreeModule R.obj → Prop}

/-- The restriction of a linear map to an invariant submodule. -/
noncomputable abbrev restrictEnd (W : Submodule (MvPolynomial (Fin n) C) N)
    (hW : ∀ v ∈ W, δ v ∈ W) : W →ₗ[MvPolynomial (Fin n) C] W :=
  δ.restrict hW

variable {W : ℕ → Submodule (MvPolynomial (Fin n) C) N} (hW : ∀ i, G.IsHomogeneous (W i))
  (hWδ : ∀ i, ∀ v ∈ W (i + 1), δ v ∈ W i) (hmono : Monotone W)

omit [Module C N] [IsScalarTower C (MvPolynomial (Fin n) C) N] in
include hWδ hmono in
theorem mapsTo_filtration (i : ℕ) : ∀ v ∈ W i, δ v ∈ W i := fun v hv =>
  hWδ i v (hmono (Nat.le_succ i) hv)

include hWδ hmono hδ hδδ in
/-- **A totalised dual is built from the Koszul duals of the quotients of a filtration that the
further differential lowers.** -/
theorem prop_totalisedDual_of_filtration (hQ : SemifreeModule.IsCofibreClosed Q)
    (hbot : W 0 = ⊥) (L : ℕ)
    (hgr : ∀ i < L, ∀ (hP : (hW (i + 1)).sub.IsHomogeneous
        ((W i).comap (W (i + 1)).subtype)) (P : SemifreeModule R.obj)
      (c : P.toDGModule ⟶ (hP.quotient.koszulDual k).restrictScalars ρ),
      DGModule.quasiIsomorphisms R.obj c → Q P)
    {X : SemifreeModule R.obj}
    (q : X.toDGModule ⟶ ((hW L).sub.totalisedDual
      (restrictEnd δ (W L) (mapsTo_filtration δ hWδ hmono L))
      (fun m v hv => hδ m v.1 hv) (fun v => Subtype.ext (hδδ v.1)) k).restrictScalars ρ)
    (hq : DGModule.quasiIsomorphisms R.obj q) : Q X := by
  induction L generalizing X with
  | zero =>
    have : Subsingleton (W 0) := by rw [hbot]; infer_instance
    refine hQ.of_acyclic fun m x hx => ?_
    exact (hq m).2 x hx (Subsingleton.elim (α := Finset (Fin n) → W 0) 0 (q.toLinearMap x) ▸
      zero_mem _)
  | succ L ih =>
    have hle : W L ≤ W (L + 1) := hmono (Nat.le_succ L)
    have hP : (hW (L + 1)).sub.IsHomogeneous ((W L).comap (W (L + 1)).subtype) := fun x hx m => by
      have h := component_map (G := (hW (L + 1)).sub) (G' := G) (d := 0) (W (L + 1)).subtype
        (fun m v hv => by rw [add_zero]; exact hv) m x
      rw [add_zero] at h
      exact Submodule.mem_comap.2 (h ▸ hW L x.1 hx m)
    have hι : ∀ m, ∀ v ∈ (hW L).sub.piece m, Submodule.inclusion hle v ∈ (hW (L + 1)).sub.piece m :=
      fun m v hv => hv
    have hπ : ∀ m, ∀ v ∈ (hW (L + 1)).sub.piece m,
        ((W L).comap (W (L + 1)).subtype).mkQ v ∈ hP.quotient.piece m :=
      fun m v hv => ⟨v, hv, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := koszulDualMap_shortExact k hι hπ (Submodule.inclusion_injective hle)
      (LinearMap.exact_iff.2 (by
        rw [Submodule.ker_mkQ]
        ext x
        exact ⟨fun hx => ⟨⟨x.1, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩))
      ((W L).comap (W (L + 1)).subtype).mkQ_surjective
    let δ₁ := restrictEnd δ (W L) (mapsTo_filtration δ hWδ hmono L)
    let δ₂ := restrictEnd δ (W (L + 1)) (mapsTo_filtration δ hWδ hmono (L + 1))
    have hzero : ∀ v, ((W L).comap (W (L + 1)).subtype).mkQ (δ₂ v) = 0 := fun v =>
      (Submodule.Quotient.mk_eq_zero _).2 (hWδ L v.1 v.2)
    let T := hP.quotient.totalisedDual 0 (fun m v _ => zero_mem _) (fun _ => rfl) k
    let i' := DGModule.restrictHom ρ ((hW L).sub.totalisedDualMap (hδ := fun m v hv => hδ m v.1 hv)
      (hδδ := fun v => Subtype.ext (hδδ v.1)) (G' := (hW (L + 1)).sub) (δ' := δ₂)
      (hδ' := fun m v hv => hδ m v.1 hv) (hδδ' := fun v => Subtype.ext (hδδ v.1)) δ₁ k _ hι
      fun v => rfl)
    let p' := DGModule.restrictHom ρ ((hW (L + 1)).sub.totalisedDualMap
      (hδ := fun m v hv => hδ m v.1 hv) (hδδ := fun v => Subtype.ext (hδδ v.1))
      (G' := hP.quotient) (δ' := 0) (hδ' := fun m v _ => zero_mem _) (hδδ' := fun _ => rfl)
      δ₂ k _ hπ hzero)
    obtain ⟨e, he⟩ := exists_quasiIso_totalisedDual_of_eq_zero hP.quotient 0
      (fun m v _ => zero_mem _) (fun _ => rfl) k rfl
    obtain ⟨A, a, ha⟩ := DGModule.exists_semifree_resolution
      (((hW L).sub.totalisedDual δ₁ (fun m v hv => hδ m v.1 hv)
        (fun v => Subtype.ext (hδδ v.1)) k).restrictScalars ρ)
    obtain ⟨P, c, hc⟩ := DGModule.exists_semifree_resolution (T.restrictScalars ρ)
    refine (hQ.of_shortExact (f := i') (g := p') h₁ ?_ h₃ h₄ ha.quasiIsomorphisms hq
      hc.quasiIsomorphisms).2.1
      (ih (fun i hi => hgr i (Nat.lt_succ_of_lt hi)) a ha.quasiIsomorphisms)
      (hgr L (Nat.lt_succ_self L) hP P (c ≫ DGModule.restrictHom ρ e)
        ((DGModule.quasiIsomorphisms R.obj).comp_mem _ _ hc.quasiIsomorphisms he))
    ext x : 1
    exact congrArg (fun t : (hW L).sub.koszulDual k ⟶ hP.quotient.koszulDual k => t.toLinearMap x) h₂

end Filtration

end DerivedGeometry.SupportConditions.PolyGrading
