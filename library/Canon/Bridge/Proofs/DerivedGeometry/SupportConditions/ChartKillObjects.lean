import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.AtlasMembership
import Canon.Lemmas.DerivedGeometry.SupportConditions.StageKill
import Canon.Lemmas.RingTheory.IdempotentBaseChange

/-!
# Stages at a pair of charts with a common smooth point

Two charts cut out of the point of a nerve have a common smooth point, whose functions in degree
zero are the arrows between them and whose forms pair with the bundle there as those of the two
charts do.  So a stage of the push-forward of a module at the first chart, killed by forms with
zeros in the support condition, is killed at the second by powers of the forms vanishing on it.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `DerivedGeometry.Prestack.exists_pow_smul_eq_zero_of_chartPair`: the stages are killed.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

open SupportConditions SupportConditions.NerveModule

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {E : NerveModule U}

set_option synthInstance.maxHeartbeats 100000 in
/-- **Stages are killed at the second chart of a pair.**  With a common smooth point of two
charts reading them up to paths, a stage of the push-forward of a graded module at the first,
killed by forms with zeros in the support condition, has base changes to the second killed by
powers of the forms vanishing on the support condition. -/
theorem exists_pow_smul_eq_zero_of_chartPair (hN : IsConicalSupportCondition Y N)
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
    (hE : IsCartesian E) (hU : IsGroupoidNerve U)
    -- the first chart
    {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {C : Type u} [CommRing C] [Algebra k C]
    [Algebra (U.obj FintypeCat.point) C] (ε : U.obj FintypeCat.point)
    (hε : algebraMap (U.obj FintypeCat.point) C ε = 1)
    (hCsurj : Function.Surjective (algebraMap (U.obj FintypeCat.point) C))
    (hCzero : ∀ a, algebraMap (U.obj FintypeCat.point) C a = 0 → ε * a = 0)
    {E' : Type u} [AddCommGroup E'] [Module C E']
    {e : (eval U FintypeCat.point).obj E →ₛₗ[algebraMap (U.obj FintypeCat.point) C] E'}
    (he : (algebraMap (U.obj FintypeCat.point) C).IsBaseChangeMap e.toAddMonoidHom)
    {n : ℕ} (b : Module.Basis (Fin n) C E') (hesurj : Function.Surjective e)
    {ρR : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶ exteriorDG k C (Fin n → C)}
    {eC : CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ≃ₐ[k] C}
    (hρR : ∀ a : CommDGAlgCat.zeroCycles (algebraOf ((smoothPoints.algebra Y).app _ y)).1,
      ρR.hom.toAlgHom a.1 = algebraMap C (ExteriorAlgebra C (Fin n → C))
        (eC (CommDGAlgCat.toZeroHomology _ a)))
    {cls : Fin n → DGModule.homCycles
      (DG.differentials (algebraOf ((smoothPoints.algebra Y).app _ y)).1)
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj) (-1)}
    (hcls : ∀ j a, ρR.hom.toAlgHom ((DG.derivationOfCycle (cls j)).1 a) =
      (contractionDerivation k (LinearMap.proj j : (Fin n → C) →ₗ[C] C)).1
        (ρR.hom.toAlgHom a))
    (hspan : Submodule.span (algebraOf ((smoothPoints.algebra Y).app _ y)).1.zeroHomology
      (Set.range fun j => DGModule.homClass (cls j)) = ⊤)
    -- the module and its stage
    (ξ : Fin n → (eval U FintypeCat.point).obj E →ₗ[U.obj FintypeCat.point] U.obj FintypeCat.point)
    (hξ : ∀ j x, algebraMap (U.obj FintypeCat.point) C (ξ j x) = b.repr (e x) j)
    {M : Type u} [AddCommGroup M] [Module C M] [Module (U.obj FintypeCat.point) M]
    [IsScalarTower (U.obj FintypeCat.point) C M]
    [Module (MvPolynomial (Fin n) C) M] [IsScalarTower C (MvPolynomial (Fin n) C) M]
    (G : PolyGrading C n M) {Z : Set (MvPolynomial (Fin n) C)}
    (hkill : ∀ f ∈ Z, ∀ v : M, f • v = 0)
    (hZ : ∀ P : Ideal (MvPolynomial (Fin n) C), P.IsPrime → Z ⊆ P →
      ∃ p ∈ N y, p.asIdeal.comap (chartForm eC cls) = P)
    (L : EquivariantGraded E) (ι : ∀ m, L.piece m ⟶ (pushPoly hE hU ξ G).piece m)
    [∀ m, Mono (ι m)]
    (hact : ∀ m x v,
      (eval U FintypeCat.point).map (ι (m - 2)) (L.act m FintypeCat.point ⟨PUnit.unit⟩ x v) =
        (pushPoly hE hU ξ G).act m FintypeCat.point ⟨PUnit.unit⟩ x
          ((eval U FintypeCat.point).map (ι m) v))
    -- the second chart
    {y₂ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {C₂ : Type u} [CommRing C₂] [Algebra k C₂]
    [Algebra (U.obj FintypeCat.point) C₂] (ε₂ : U.obj FintypeCat.point)
    (hε₂ : algebraMap (U.obj FintypeCat.point) C₂ ε₂ = 1)
    (hC₂surj : Function.Surjective (algebraMap (U.obj FintypeCat.point) C₂))
    {E₂ : Type u} [AddCommGroup E₂] [Module C₂ E₂]
    {e₂ : (eval U FintypeCat.point).obj E →ₛₗ[algebraMap (U.obj FintypeCat.point) C₂] E₂}
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) C₂ E₂) (he₂surj : Function.Surjective e₂)
    {ρR₂ : (algebraOf ((smoothPoints.algebra Y).app _ y₂)).1 ⟶ exteriorDG k C₂ (Fin n₂ → C₂)}
    {eC₂ : CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y₂)).1 ≃ₐ[k] C₂}
    (hρR₂ : ∀ a : CommDGAlgCat.zeroCycles (algebraOf ((smoothPoints.algebra Y).app _ y₂)).1,
      ρR₂.hom.toAlgHom a.1 = algebraMap C₂ (ExteriorAlgebra C₂ (Fin n₂ → C₂))
        (eC₂ (CommDGAlgCat.toZeroHomology _ a)))
    {cls₂ : Fin n₂ → DGModule.homCycles
      (DG.differentials (algebraOf ((smoothPoints.algebra Y).app _ y₂)).1)
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y₂)).1.obj) (-1)}
    (hcls₂ : ∀ j a, ρR₂.hom.toAlgHom ((DG.derivationOfCycle (cls₂ j)).1 a) =
      (contractionDerivation k (LinearMap.proj j : (Fin n₂ → C₂) →ₗ[C₂] C₂)).1
        (ρR₂.hom.toAlgHom a))
    {F : GradedAction C₂ E₂}
    (f : GradedAction.Hom (L.gradedAction (S := FintypeCat.point) ⟨PUnit.unit⟩) F
      (algebraMap (U.obj FintypeCat.point) C₂) e₂)
    (hf : ∀ m, (algebraMap (U.obj FintypeCat.point) C₂).IsBaseChangeMap
      (f.app m).toAddMonoidHom)
    -- the common smooth point
    {y₁ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (d : SSet.Edge y y₁) (d₂ : SSet.Edge y₂ y₁)
    {φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1}
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ d.edge)
    {φ₂ : (algebraOf ((smoothPoints.algebra Y).app _ y₂)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1}
    (hφ₂ : (algebraEdge φ₂).edge = (smoothPoints.algebra Y).app _ d₂.edge)
    {C₁ : Type u} [CommRing C₁] [Algebra k C₁] {W₁ : Type u} [AddCommGroup W₁] [Module C₁ W₁]
    [Module k W₁] [IsScalarTower k C₁ W₁]
    {ρR₁ : (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1 ⟶ exteriorDG k C₁ W₁}
    {e₁ : CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1 ≃ₐ[k] C₁}
    (hρR₁ : ∀ a : CommDGAlgCat.zeroCycles (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1,
      ρR₁.hom.toAlgHom a.1 = algebraMap C₁ (ExteriorAlgebra C₁ W₁)
        (e₁ (CommDGAlgCat.toZeroHomology _ a)))
    (g : C →ₐ[k] C₁) {w : (Fin n → C) →+ W₁} {hw : ∀ c x, w (c • x) = g c • w x}
    {P : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      PathForms.obj (exteriorDG k C₁ W₁)} {v v' : Fin 2}
    (hv : P ≫ PathForms.eval _ v = φ ≫ ρR₁)
    (hv' : P ≫ PathForms.eval _ v' = ρR ≫ exteriorMap g w hw)
    (g₂ : C₂ →ₐ[k] C₁) {w₂ : (Fin n₂ → C₂) →+ W₁} {hw₂ : ∀ c x, w₂ (c • x) = g₂ c • w₂ x}
    {P₂ : (algebraOf ((smoothPoints.algebra Y).app _ y₂)).1 ⟶
      PathForms.obj (exteriorDG k C₁ W₁)} {v₂ v₂' : Fin 2}
    (hv₂ : P₂ ≫ PathForms.eval _ v₂ = φ₂ ≫ ρR₁)
    (hv₂' : P₂ ≫ PathForms.eval _ v₂' = ρR₂ ≫ exteriorMap g₂ w₂ hw₂)
    -- its functions are the arrows, and its forms pair with the bundle
    (ρ : U.obj arrowSet →+* C₁) (hρ : Function.Surjective ρ)
    (hin : ∀ c, ρ (U.map (FintypeCat.point.inlHom FintypeCat.point) c) =
      g₂ (algebraMap (U.obj FintypeCat.point) C₂ c))
    (hout : ∀ c, ρ (U.map (FintypeCat.point.inrHom FintypeCat.point) c) =
      g (algebraMap (U.obj FintypeCat.point) C c))
    (hker : ∀ a, ρ a = 0 ↔ U.map (FintypeCat.point.inlHom FintypeCat.point) ε₂ *
      U.map (FintypeCat.point.inrHom FintypeCat.point) ε * a = 0)
    (l : W₁ →ₗ[C₁] (eval U arrowSet).obj E →ₛₗ[ρ] C₁)
    (hl : ∀ x z, l (w x) (transition E (FintypeCat.point.inrHom FintypeCat.point) z) =
      g (∑ j, b.repr (e z) j * x j))
    (hl₂ : ∀ x z, l (w₂ x) (transition E (FintypeCat.point.inlHom FintypeCat.point) z) =
      g₂ (∑ j, b₂.repr (e₂ z) j * x j))
    -- the form
    {h : MvPolynomial (Fin n₂) C₂}
    (hh : chartForm eC₂ cls₂ h ∈ PrimeSpectrum.vanishingIdeal (N y₂))
    (x : (F.toFamily b₂).Total) : ∃ r : ℕ, h ^ r • x = 0 := by
  classical
  let := g.toRingHom.toAlgebra
  have := hft y
  have := hft y₂
  have := hft y₁
  choose b₀ hb₀ using fun j => hesurj (b j)
  choose b₀₂ hb₀₂ using fun j => he₂surj (b₂ j)
  have hdual : ∀ i j, algebraMap (U.obj FintypeCat.point) C (ξ j (b₀ i)) =
      if i = j then 1 else 0 := fun i j => by
    rw [hξ, hb₀, b.repr_self, Finsupp.single_apply]
  have hgen : ∀ z : (eval U FintypeCat.point).obj E,
      ∃ c : Fin n → U.obj FintypeCat.point, ε • z = ∑ i, c i • b₀ i := fun z => by
    have h0 : e.toAddMonoidHom (z - ∑ i, ξ i z • b₀ i) = 0 := by
      show e (z - ∑ i, ξ i z • b₀ i) = 0
      simp only [map_sub, map_sum, map_smulₛₗ, hξ, hb₀, b.sum_repr, sub_self]
    have h := he.smul_eq_zero_of_surjective hCsurj hCzero h0
    rw [smul_sub, sub_eq_zero, Finset.smul_sum] at h
    exact ⟨fun i => ε * ξ i z, h.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)⟩
  let m : Fin n → Module.Dual C₁ W₁ := fun j =>
    { toFun := fun z => l z (transition E (FintypeCat.point.inrHom FintypeCat.point) (b₀ j))
      map_add' := fun z z' => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun c z => by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  obtain ⟨hφf, hφs⟩ := isFlatMap_and_smooth_of_smoothPoints d hφ
  obtain ⟨hφ₂f, hφ₂s⟩ := isFlatMap_and_smooth_of_smoothPoints d₂ hφ₂
  refine exists_pow_smul_eq_zero_of_stage hE hU
    (algebraOf ((smoothPoints.algebra Y).app _ y)).2
    (algebraOf ((smoothPoints.algebra Y).app _ y₂)).2
    (algebraOf ((smoothPoints.algebra Y).app _ y₁)).2 (hqs y) (hqs y₂) (hqs y₁)
    hφf hφs hφ₂f hφ₂s (fun _ _ => N.mem_iff_of_liesOver d hφ)
    (fun _ _ => N.mem_iff_of_liesOver d₂ hφ₂) ξ hρR hcls hspan ε hε hCsurj G
    hkill hZ L ι hact hρR₂ hcls₂ ε₂ hε₂ hC₂surj b₀₂ b₂ hb₀₂ f hf g₂.toRingHom ρ hin hout hρ hker
    hρR₁ hv hv' hv₂ hv₂' (RingHom.id C₁) (fun _ => rfl) (fun _ => rfl) (m := m)
    (a := fun i j => ρ (formPull ξ j (pointCoords hE FintypeCat.point (b₀₂ i))))
    (fun j z => ?_) (fun i z => ?_) (fun _ _ => rfl) hh x
  · show l (w z) (transition E (FintypeCat.point.inrHom FintypeCat.point) (b₀ j)) = g (z j)
    simp [hl, hb₀, Finsupp.single_apply]
  · show ∑ j, ρ (formPull ξ j (pointCoords hE FintypeCat.point (b₀₂ i))) *
      l (w₂ z) (transition E (FintypeCat.point.inrHom FintypeCat.point) (b₀ j)) = g₂ (z i)
    rw [← arrow_pairing_transition hE b₀ ξ ρ hout hε hdual hgen (l (w₂ z)) (b₀₂ i), hl₂]
    simp [hb₀₂, Finsupp.single_apply]

end DerivedGeometry.Prestack

end
