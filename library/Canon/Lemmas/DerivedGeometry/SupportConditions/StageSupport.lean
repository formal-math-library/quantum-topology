import Canon.Lemmas.DerivedGeometry.SingularSupport.ClassPullback
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.KoszulMember
import Canon.Lemmas.DerivedGeometry.SupportConditions.PushTwisted

/-!
# The stages of a pushed chart module are supported in the locus

Two Koszul charts `R`, `R₂` have points of the singularities cut out by forms in the classes of
their contractions.  Over an algebra `R₁` smooth over both, where these classes are related by a
matrix, a form whose function vanishes on the locus of `R₂` becomes, transported along the matrix,
nilpotent modulo forms whose zeros are points of the locus of `R`.  So what is killed by those
forms of `R` is killed by powers of the transported form, and the finitely generated stages of the
twisted tensor product of a chart module have resolved Koszul duals with support in the locus.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `DerivedGeometry.SupportConditions.mem_radical_span_of_pullbackLocus`: the transport.
* `DerivedGeometry.SupportConditions.exists_pow_smul_eq_zero_of_pullbackLocus`: on modules.
* `DerivedGeometry.SupportConditions.TwistedTensor.isCoherent_and_mapSupport_subset`: the
  stages.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry.SupportConditions

open DGModule (homClass homCycles quasiIsomorphisms)
open scoped TensorProduct

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {R R₂ R₁ : CommDGAlgCat.{u} k}
  [Fact (IsSemifree R)] [Fact (IsSemifree R₂)] [Fact (IsSemifree R₁)] (hR : IsSemifree R)
  (hR₂ : IsSemifree R₂) (hR₁ : IsSemifree R₁) [Algebra.FiniteType k R.zeroHomology]
  [Algebra.FiniteType k R₂.zeroHomology] [Algebra.FiniteType k R₁.zeroHomology]
  (hqR : DG.IsQuasiSmoothAlgebra ⟨R, hR⟩) (hqR₂ : DG.IsQuasiSmoothAlgebra ⟨R₂, hR₂⟩)
  (hqR₁ : DG.IsQuasiSmoothAlgebra ⟨R₁, hR₁⟩)
  {φ : R ⟶ R₁} (hφ : IsFlatMap φ) (hφs : (zeroHomologyMap φ).toRingHom.Smooth)
  {φ₂ : R₂ ⟶ R₁} (hφ₂ : IsFlatMap φ₂) (hφ₂s : (zeroHomologyMap φ₂).toRingHom.Smooth)
  {C : Type u} [CommRing C] [Algebra k C] {n : ℕ} (e : R.zeroHomology ≃ₐ[k] C)
  {ξ : Fin n → homCycles (DG.differentials R) (DGModule.self R.obj) (-1)}
  (hspan : Submodule.span R.zeroHomology (Set.range fun j => homClass (ξ j)) = ⊤)
  {C₂ : Type u} [CommRing C₂] [Algebra k C₂] {n₂ : ℕ} (e₂ : R₂.zeroHomology ≃ₐ[k] C₂)
  {ξ₂ : Fin n₂ → homCycles (DG.differentials R₂) (DGModule.self R₂.obj) (-1)}
  {N : Set (PrimeSpectrum (DG.SingularityRing R))}
  {N₂ : Set (PrimeSpectrum (DG.SingularityRing R₂))}
  {N₁ : Set (PrimeSpectrum (DG.SingularityRing R₁))}
  (hN : ∀ q p, DG.LiesOver φ q p → (q ∈ N₁ ↔ p ∈ N))
  (hN₂ : ∀ q p, DG.LiesOver φ₂ q p → (q ∈ N₁ ↔ p ∈ N₂))
  {a : Fin n₂ → Fin n → R₁.zeroHomology}
  (hrel : ∀ i, ∃ η : Fin n → DG.DegreeTwoClass R₁,
    (∀ j, DG.IsRelatedClass φ (homClass (ξ j)) (η j)) ∧
      DG.IsRelatedClass φ₂ (homClass (ξ₂ i)) (∑ j, a i j • η j))
  {Z : Set (MvPolynomial (Fin n) C)}
  (hZ : ∀ P : Ideal (MvPolynomial (Fin n) C), P.IsPrime → Z ⊆ P →
    ∃ p ∈ N, p.asIdeal.comap (chartForm e ξ) = P)
  {B : Type u} [CommRing B] (β : R₁.zeroHomology →+* B) (x : Fin n → B)
  {α : C →+* B} (hα : ∀ r, β (zeroHomologyMap φ r) = α (e r))
  {α₂ : C₂ →+* B} (hα₂ : ∀ r, β (zeroHomologyMap φ₂ r) = α₂ (e₂ r))
  {g : MvPolynomial (Fin n₂) C₂}
  (hgN : chartForm e₂ ξ₂ g ∈ PrimeSpectrum.vanishingIdeal N₂)

include hR hR₂ hR₁ hqR hqR₂ hqR₁ hφ hφs hφ₂ hφ₂s hspan hN hN₂ hrel hZ hα hα₂ hgN

/-- **Transport of equations.**  A form vanishing on the locus of the second chart, read in any
algebra over the common refinement through the matrix of the classes, lies in the radical of the
forms whose zeros are points of the locus of the first. -/
theorem mem_radical_span_of_pullbackLocus :
    MvPolynomial.eval₂Hom α₂ (fun i => ∑ j, β (a i j) * x j) g ∈
      (Ideal.span (MvPolynomial.eval₂Hom α x '' Z)).radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro P ⟨hle, hP⟩
  let K := FractionRing (B ⧸ P)
  let i : B →+* K := (algebraMap (B ⧸ P) K).comp (Ideal.Quotient.mk P)
  have hi : ∀ b, i b = 0 ↔ b ∈ P := fun b => by
    rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  let π : MvPolynomial (Fin n) C →+* K := i.comp (MvPolynomial.eval₂Hom α x)
  obtain ⟨p, hp, hpπ⟩ := hZ (RingHom.ker π) (RingHom.ker_isPrime π) fun f hf =>
    (hi _).2 (hle (Ideal.subset_span ⟨f, hf, rfl⟩))
  have hsurj := chartForm_surjective e ξ hspan
  have hker : RingHom.ker (chartForm e ξ) ≤ RingHom.ker π := fun f hf => by
    rw [← hpπ, Ideal.mem_comap, (hf : chartForm e ξ f = 0)]
    exact zero_mem _
  let ev : DG.SingularityRing R →+* K := RingHom.liftOfSurjective _ hsurj ⟨π, hker⟩
  have hev : ∀ f, ev (chartForm e ξ f) = π f := fun f =>
    RingHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv hsurj) _ f
  have hevp : RingHom.ker ev = p.asIdeal := Ideal.ext fun y => by
    obtain ⟨f, rfl⟩ := hsurj y
    rw [RingHom.mem_ker, hev, ← RingHom.mem_ker, ← hpπ, Ideal.mem_comap]
  obtain ⟨Φ, -, hΦι, hΦq, hext⟩ := DG.exists_pullbackHom hR hR₁ hqR hqR₁ hφ hφs
  obtain ⟨Φ₂, hΦ₂a, hΦ₂ι, hΦ₂q, -⟩ := DG.exists_pullbackHom hR₂ hR₁ hqR₂ hqR₁ hφ₂ hφ₂s
  obtain ⟨ev', hev', hev'a⟩ := hext ev (i.comp β) (RingHom.ext fun r => by
    show i (β (zeroHomologyMap φ r)) = ev (algebraMap _ _ r)
    rw [hα, show algebraMap _ (DG.SingularityRing R) r = chartForm e ξ (MvPolynomial.C (e r)) by
      rw [chartForm_C, e.symm_apply_apply], hev]
    exact congrArg i (MvPolynomial.eval₂Hom_C _ _ _).symm)
  let q : PrimeSpectrum (DG.SingularityRing R₁) := ⟨RingHom.ker ev', RingHom.ker_isPrime ev'⟩
  have hqp : PrimeSpectrum.comap Φ q = p :=
    PrimeSpectrum.ext ((RingHom.comap_ker ev' Φ).trans (hev'.symm ▸ hevp))
  have hq : q ∈ N₁ := (hN q p ((hΦq q p).2 hqp)).2 hp
  have h0 : ev' (Φ₂ (chartForm e₂ ξ₂ g)) = 0 :=
    (PrimeSpectrum.mem_vanishingIdeal _ _).1 hgN _ ((hN₂ q _ ((hΦ₂q q _).2 rfl)).1 hq)
  have hcomp : (ev'.comp Φ₂).comp (chartForm e₂ ξ₂) =
      i.comp (MvPolynomial.eval₂Hom α₂ fun i => ∑ j, β (a i j) * x j) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · simp only [RingHom.comp_apply, chartForm_C, hΦ₂a, MvPolynomial.eval₂Hom_C]
      rw [← RingHom.comp_apply ev', hev'a, RingHom.comp_apply, hα₂, e₂.apply_symm_apply]
    · obtain ⟨η, hη, hη₂⟩ := hrel l
      simp only [RingHom.comp_apply, chartForm_X, hΦ₂ι _ _ hη₂, MvPolynomial.eval₂Hom_X', map_sum,
        map_smul, Algebra.smul_def, map_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← RingHom.comp_apply ev', hev'a, RingHom.comp_apply, ← hΦι _ _ (hη j),
        ← RingHom.comp_apply ev', hev', ← chartForm_X e ξ j, hev]
      exact congrArg (_ * i ·) (MvPolynomial.eval₂Hom_X' _ _ _)
  exact (hi _).1 ((RingHom.congr_fun hcomp g).symm.trans h0)

/-- **Transport on modules.**  A power of the form kills every module over the second chart that
embeds, semilinearly along the transport, in a module killed by the forms of the first. -/
theorem exists_pow_smul_eq_zero_of_pullbackLocus :
    ∃ m : ℕ, ∀ (W : Type u) [AddCommGroup W] [Module B W],
      (∀ f ∈ Z, ∀ w : W, MvPolynomial.eval₂Hom α x f • w = 0) →
      ∀ (V : Type u) [AddCommGroup V] [Module (MvPolynomial (Fin n₂) C₂) V] (j : V →+ W),
        Function.Injective j →
        (∀ p v, j (p • v) = MvPolynomial.eval₂Hom α₂ (fun i => ∑ l, β (a i l) * x l) p • j v) →
        ∀ v : V, g ^ m • v = 0 := by
  obtain ⟨m, hm⟩ := mem_radical_span_of_pullbackLocus hR hR₂ hR₁ hqR hqR₂ hqR₁ hφ hφs hφ₂ hφ₂s e
    hspan e₂ hN hN₂ hrel hZ β x hα hα₂ hgN
  refine ⟨m, fun W _ _ hW V _ _ j hj hlin v => hj ?_⟩
  rw [map_zero, hlin, map_pow]
  generalize j v = w
  generalize MvPolynomial.eval₂Hom α₂ (fun i => ∑ l, β (a i l) * x l) g ^ m = y at hm ⊢
  induction hm using Submodule.span_induction generalizing w with
  | mem y hy =>
    obtain ⟨f, hf, rfl⟩ := hy
    exact hW f hf w
  | zero => exact zero_smul _ _
  | add y z _ _ hy hz => rw [add_smul, hy, hz, add_zero]
  | smul c y _ hy => rw [smul_eq_mul, mul_smul, hy, smul_zero]

omit hR₂ hqR₂ hφ₂ hφ₂s hN₂ hrel hα hα₂ hgN [Algebra.FiniteType k R₂.zeroHomology] in
omit β x in
/-- **The stages.**  A finitely generated homogeneous submodule of the twisted tensor product of a
module killed by the forms has resolved Koszul duals that are coherent with singular support in
the locus. -/
theorem TwistedTensor.isCoherent_and_mapSupport_subset [IsNoetherianRing C]
    {C₁ : Type u} [CommRing C₁] [Algebra C C₁] {σ : C →+* C₁} {gm : Fin n → Fin n → C₁}
    (hNconic : DG.IsConicClosed N) {ψ : R ⟶ R₁} (hψ : IsFlatMap ψ)
    (hψs : (zeroHomologyMap ψ).toRingHom.Smooth)
    (hNψ : ∀ q p, DG.LiesOver ψ q p → (q ∈ N₁ ↔ p ∈ N))
    (β₁ : R₁.zeroHomology →+* C₁) (hβ : ∀ r, β₁ (zeroHomologyMap φ r) = algebraMap C C₁ (e r))
    (hβψ : ∀ r, β₁ (zeroHomologyMap ψ r) = σ (e r))
    (hrelψ : ∀ i, ∃ (b : Fin n → R₁.zeroHomology) (η : Fin n → DG.DegreeTwoClass R₁),
      (∀ j, β₁ (b j) = gm i j) ∧ (∀ j, DG.IsRelatedClass φ (homClass (ξ j)) (η j)) ∧
        DG.IsRelatedClass ψ (homClass (ξ i)) (∑ j, b j • η j))
    (ρ : R ⟶ exteriorDG k C (Fin n → C))
    (hρ : ∀ a : CommDGAlgCat.zeroCycles R, ρ.hom.toAlgHom a.1 =
      algebraMap C (ExteriorAlgebra C (Fin n → C)) (e (CommDGAlgCat.toZeroHomology R a)))
    (hξ : ∀ j a, ρ.hom.toAlgHom ((DG.derivationOfCycle (ξ j)).1 a) =
      (contractionDerivation k (LinearMap.proj j : (Fin n → C) →ₗ[C] C)).1 (ρ.hom.toAlgHom a))
    {M : Type u} [AddCommGroup M] [Module C M] [Module (MvPolynomial (Fin n) C) M]
    [IsScalarTower C (MvPolynomial (Fin n) C) M] (G : PolyGrading C n M)
    (hkill : ∀ f ∈ Z, ∀ v : M, f • v = 0)
    {T : Submodule (MvPolynomial (Fin n) C) (TwistedTensor σ gm C₁ M)}
    (hT : (TwistedTensor.grading σ gm C₁ G).IsHomogeneous T) (hfg : T.FG) (l : ℤ)
    {L : SemifreeModule R.obj}
    (π : L.toDGModule ⟶ ((hT.sub.shift l).koszulDual k).restrictScalars ρ.hom)
    (hπ : quasiIsomorphisms R.obj π) :
    L.toDGModule.IsCoherent ∧ DG.mapSupport L ⊆ N := by
  have : Module.Finite (MvPolynomial (Fin n) C) T := Module.Finite.iff_fg.2 hfg
  refine isCoherent_and_mapSupport_subset_of_koszulDual ρ e hρ ξ hξ hspan hNconic
    (hT.sub.shift l) π hπ fun p g _ hgN v => ?_
  choose b η hb hη hη' using hrelψ
  let ι : C₁ →+* C₁ ⊗[C] MvPolynomial (Fin n) C := Algebra.TensorProduct.includeLeftRingHom
  obtain ⟨m, hm⟩ := mem_radical_span_of_pullbackLocus (α := ι.comp (algebraMap C C₁))
    (α₂ := ι.comp σ) hR hR hR₁ hqR hqR hqR₁ hφ hφs hψ hψs e hspan e hN hNψ
    (fun i => ⟨η i, hη i, hη' i⟩) hZ (ι.comp β₁) (fun j => (1 : C₁) ⊗ₜ MvPolynomial.X j)
    (fun r => congrArg ι (hβ r)) (fun r => congrArg ι (hβψ r)) hgN
  refine ⟨m, Subtype.ext ?_⟩
  rw [Submodule.coe_smul, ZeroMemClass.coe_zero]
  refine TwistedTensor.smul_eq_zero_of_twistHom_mem (fun f : Z => f.1) (fun f => hkill f.1 f.2)
    ?_ v.1
  have hright : MvPolynomial.eval₂Hom (ι.comp (algebraMap C C₁))
      (fun j => (1 : C₁) ⊗ₜ MvPolynomial.X j) =
      (Algebra.TensorProduct.includeRight : MvPolynomial (Fin n) C →ₐ[C] _).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      exact ((Algebra.TensorProduct.includeRight :
        MvPolynomial (Fin n) C →ₐ[C] C₁ ⊗[C] _).commutes c).symm) fun j => by
      rw [MvPolynomial.eval₂Hom_X']
      rfl
  rw [map_pow, TwistedTensor.twistHom]
  simp only [ι, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, hb,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hright] at hm
  rwa [Set.image_eq_range] at hm

end DerivedGeometry.SupportConditions
