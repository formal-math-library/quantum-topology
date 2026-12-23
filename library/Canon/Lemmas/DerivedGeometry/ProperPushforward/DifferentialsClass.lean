import Canon.Lemmas.DerivedGeometry.ProperPushforward.ConnectingClass
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Differentials as connecting classes

Let `f : X ⟶ Y` be a map of pairs along which the module of `Y` is the base change of that of `X`,
such that the kernel of `H₀(X) → H₀(Y) = R` is the ideal of the diagonal of `R` for two sections
`l`, `r` with `R ⊗ R ≅ H₀(X)`, and the module of `X` has homology `R` in degree zero.  The
connecting classes of `r x - l x` identify the differentials of `R` with the homology in degree
one of the module of `Y`.

## Main results

* `DerivedGeometry.SemifreePair.IsConnecting.mk_eq_mk`: classes only depend on scalars modulo the
  square of the kernel;
* `DerivedGeometry.SemifreePair.exists_differentialsEquiv`: the identification.
-/

universe u

open CategoryTheory TensorProduct CommDGAlgCat

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k] {X Y : SemifreePair k}

/-- Connecting classes only depend on the classes of the scalars modulo the square of the
kernel. -/
theorem IsConnecting.mk_eq_mk {f : X ⟶ Y} {m : X.module.toDGModule.carrier}
    (hm : m ∈ X.module.toDGModule.cycles 0) (hX : X.module.toDGModule.HomologyVanishes 1)
    (hY : ∀ b ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d b = 0 →
      ∃ c ∈ Y.alg.1.obj.deg 2, Y.alg.1.obj.d c = b)
    (hker : ∀ c ∈ zeroCycles X.alg.1,
      (∃ a ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d a = (algMap f).hom.toAlgHom c) →
        c • m ∈ X.module.toDGModule.boundaries 0)
    {g g' : zeroCycles X.alg.1} {z z' : Y.module.toDGModule.cycles 1}
    (h : IsConnecting f m g.1 z.1) (h' : IsConnecting f m g'.1 z'.1)
    (hsq : CommDGAlgCat.toZeroHomology X.alg.1 g - CommDGAlgCat.toZeroHomology X.alg.1 g' ∈
      RingHom.ker (zeroHomologyMap (algMap f)).toRingHom ^ 2) :
    (QuotientAddGroup.mk z : Y.module.toDGModule.homology 1) = QuotientAddGroup.mk z' := by
  rw [← map_sub] at hsq
  have hI := (SemifreeModule.toZeroHomology_mem_ker_iff (algMap f) (g - g')).1
    (Ideal.pow_le_self two_ne_zero hsq)
  obtain ⟨z'', hz''⟩ := exists_isConnecting f (hker _ (g - g').2 hI) hI
  have h₀ := hz''.mem_boundaries_of_mem_sq (g - g').2 hm hX hY hker hsq
  have h₁ := hz''.add h'
  rw [show (g - g').1 + g'.1 = g.1 from sub_add_cancel g.1 g'.1] at h₁
  refine QuotientAddGroup.eq.2 ?_
  show -z.1 + z'.1 ∈ Y.module.toDGModule.boundaries 1
  have key : -z.1 + z'.1 = -(z.1 - (z'' + z'.1)) - z'' := by abel
  rw [key]
  exact sub_mem (neg_mem (h.sub_mem_boundaries h₁ hm hX hY)) h₀

variable {f : X ⟶ Y}

/-- **The differentials are the classes of degree one of a base change along a diagonal.** -/
theorem exists_differentialsEquiv
    (hf : DGModule.quasiIsomorphisms Y.alg.1.obj
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)))
    (hX : ∀ e < 0, X.alg.1.obj.deg e = ⊥) (hY : ∀ e < 0, Y.alg.1.obj.deg e = ⊥)
    (hY₁ : ∀ b ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d b = 0 →
      ∃ c ∈ Y.alg.1.obj.deg 2, Y.alg.1.obj.d c = b)
    (hM : ∀ e < 0, X.module.toDGModule.HomologyVanishes e)
    (hM₁ : X.module.toDGModule.HomologyVanishes 1) {m : X.module.toDGModule.homology 0}
    (hgen : ∀ x, ∃ c : X.alg.1.zeroHomology, c • m = x)
    (hann : ∀ c : X.alg.1.zeroHomology, c • m = 0 ↔ zeroHomologyMap (algMap f) c = 0)
    (l r : Y.alg.1.zeroHomology →ₐ[k] X.alg.1.zeroHomology)
    (hl : ∀ x, zeroHomologyMap (algMap f) (l x) = x)
    (hr : ∀ x, zeroHomologyMap (algMap f) (r x) = x)
    (hlr : Function.Bijective (Algebra.TensorProduct.productMap l r)) :
    ∃ ν : Ω[Y.alg.1.zeroHomology⁄k] ≃ₗ[Y.alg.1.zeroHomology] Y.module.toDGModule.homology 1,
      ∀ (x : Y.alg.1.zeroHomology) (g : zeroCycles X.alg.1) (m₀ : X.module.toDGModule.cycles 0)
        (z : Y.module.toDGModule.cycles 1),
        QuotientAddGroup.mk m₀ = m → CommDGAlgCat.toZeroHomology X.alg.1 g = r x - l x →
        IsConnecting f m₀.1 g.1 z.1 →
        ν (KaehlerDifferential.D k _ x) = QuotientAddGroup.mk z := by
  classical
  let R := Y.alg.1.zeroHomology
  let φ := zeroHomologyMap (algMap f)
  let π := CommDGAlgCat.toZeroHomology X.alg.1
  let E : R ⊗[k] R →ₐ[k] X.alg.1.zeroHomology := Algebra.TensorProduct.productMap l r
  let I := RingHom.ker φ.toRingHom
  let J := KaehlerDifferential.ideal k R
  have hE : φ.comp E = Algebra.TensorProduct.lmul' (S := R) k := by
    refine Algebra.TensorProduct.ext' fun a b => ?_
    show φ (E (a ⊗ₜ b)) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul, hl, hr,
      Algebra.TensorProduct.lmul'_apply_tmul]
  have hJI : J.map E.toRingHom = I := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun t ht => ?_) fun c hc => ?_
    · exact (DFunLike.congr_fun hE t).trans ht
    · obtain ⟨t, rfl⟩ := hlr.2 c
      exact Ideal.mem_map_of_mem E.toRingHom ((DFunLike.congr_fun hE t).symm.trans hc)
  have hsq : ∀ t, E t ∈ I ^ 2 ↔ t ∈ J ^ 2 := fun t => by
    rw [← hJI, ← Ideal.map_pow]
    refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem E.toRingHom h⟩
    obtain ⟨t', ht', e⟩ := (Ideal.mem_map_iff_of_surjective E.toRingHom hlr.2).1 h
    exact hlr.1 e ▸ ht'
  obtain ⟨m₁, rfl⟩ := QuotientAddGroup.mk_surjective m
  -- the hypotheses on cycles
  have hcyc : ∀ c : zeroCycles X.alg.1, c.1 • m₁.1 ∈ X.module.toDGModule.cycles 0 := fun c =>
    have h := X.module.toDGModule.smul_mem c.2.1 m₁.2.1
    ⟨h, by
      show X.module.toDGModule.d (c.1 • m₁.1) = 0
      rw [X.module.toDGModule.d_smul _ c.2.1, c.2.2, m₁.2.2, zero_smul, smul_zero, smul_zero,
        add_zero]⟩
  have hmk : ∀ c : zeroCycles X.alg.1,
      (π c • (QuotientAddGroup.mk m₁ : X.module.toDGModule.homology 0)) =
        QuotientAddGroup.mk ⟨c.1 • m₁.1, hcyc c⟩ := fun c => rfl
  have hbd : ∀ c : zeroCycles X.alg.1, c.1 • m₁.1 ∈ X.module.toDGModule.boundaries 0 ↔
      π c • (QuotientAddGroup.mk m₁ : X.module.toDGModule.homology 0) = 0 := fun c => by
    rw [hmk]
    exact (QuotientAddGroup.eq_zero_iff
      (N := (X.module.toDGModule.boundaries 0).addSubgroupOf (X.module.toDGModule.cycles 0))
      ⟨c.1 • m₁.1, hcyc c⟩).symm
  have hkill : ∀ c ∈ zeroCycles X.alg.1, c • m₁.1 ∈ X.module.toDGModule.boundaries 0 ↔
      ∃ a ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d a = (algMap f).hom.toAlgHom c := fun c hc =>
    ((hbd ⟨c, hc⟩).trans (hann _)).trans
      (SemifreeModule.toZeroHomology_mem_ker_iff (algMap f) ⟨c, hc⟩)
  have hgen' : ∀ x ∈ X.module.toDGModule.cycles 0, ∃ c ∈ zeroCycles X.alg.1,
      x - c • m₁.1 ∈ X.module.toDGModule.boundaries 0 := fun x hx => by
    obtain ⟨c, hc⟩ := hgen (QuotientAddGroup.mk ⟨x, hx⟩)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨c.1, c.2, ?_⟩
    have h := QuotientAddGroup.eq.1 ((hmk c).symm.trans hc)
    exact sub_eq_neg_add x (c.1 • m₁.1) ▸ h
  have hsurj : ∀ y ∈ zeroCycles Y.alg.1, ∃ c ∈ zeroCycles X.alg.1, ∃ b ∈ Y.alg.1.obj.deg 1,
      Y.alg.1.obj.d b = (algMap f).hom.toAlgHom c - y := fun y hy => by
    obtain ⟨c, hc⟩ :=
      Ideal.Quotient.mk_surjective (l (CommDGAlgCat.toZeroHomology Y.alg.1 ⟨y, hy⟩))
    obtain ⟨b, hb, e⟩ := Ideal.Quotient.eq.1
      ((congrArg φ hc).trans (hl (CommDGAlgCat.toZeroHomology Y.alg.1 ⟨y, hy⟩)))
    exact ⟨c.1, c.2, b, hb, e⟩
  -- the classes
  have hex : ∀ t : J, ∃ g : zeroCycles X.alg.1, π g = E t.1 ∧
      ∃ z : Y.module.toDGModule.cycles 1, IsConnecting f m₁.1 g.1 z.1 := fun t => by
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (E t.1)
    have hgI : π g ∈ I := by
      rw [← hJI]
      exact hg.symm ▸ Ideal.mem_map_of_mem E.toRingHom t.2
    have hg' := (SemifreeModule.toZeroHomology_mem_ker_iff (algMap f) g).1 hgI
    obtain ⟨z, hz⟩ := exists_isConnecting f ((hkill _ g.2).2 hg') hg'
    exact ⟨g, hg, ⟨z, hz.mem_cycles m₁.2⟩, hz⟩
  choose g hg z hz using hex
  let F : J → Y.module.toDGModule.homology 1 := fun t => QuotientAddGroup.mk (z t)
  have huniq : ∀ (t : J) (g' : zeroCycles X.alg.1) (z' : Y.module.toDGModule.cycles 1),
      π g' - E t.1 ∈ I ^ 2 → IsConnecting f m₁.1 g'.1 z'.1 → F t = QuotientAddGroup.mk z' :=
    fun t g' z' h h' => ((IsConnecting.mk_eq_mk m₁.2 hM₁ hY₁ (fun c hc => (hkill c hc).2) h'
      (hz t)) ((hg t).symm ▸ h)).symm
  have hcot : ∀ t t' : J, KaehlerDifferential.fromIdeal k R t =
      KaehlerDifferential.fromIdeal k R t' ↔ E t.1 - E t'.1 ∈ I ^ 2 := fun t t' => by
    rw [← map_sub, hsq]
    exact Ideal.toCotangent_eq J
  choose σ hσ using KaehlerDifferential.fromIdeal_surjective k R
  let ν₀ : Ω[R⁄k] → Y.module.toDGModule.homology 1 := fun c => F (σ c)
  have hν : ∀ t : J, ν₀ (KaehlerDifferential.fromIdeal k R t) = F t := fun t =>
    huniq _ (g t) (z t) ((hg t).symm ▸ (hcot t _).1 (hσ _).symm) (hz t)
  let ν : Ω[R⁄k] →ₗ[R] Y.module.toDGModule.homology 1 :=
    { toFun := ν₀
      map_add' := fun c c' => by
        refine huniq (σ (c + c')) (g (σ c) + g (σ c')) (z (σ c) + z (σ c')) ?_
          ((hz _).add (hz _))
        rw [map_add, hg, hg, ← map_add]
        exact (hcot (σ c + σ c') _).1 (by rw [map_add, hσ, hσ, hσ])
      map_smul' := fun a c => by
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (l a)
        have hba : CommDGAlgCat.toZeroHomology Y.alg.1 (zeroCyclesMap (algMap f) b) = a :=
          ((congrArg φ hb).trans (hl a) : φ (π b) = a)
        let z' : Y.module.toDGModule.cycles 1 :=
          ⟨(algMap f).hom.toAlgHom b.1 • (z (σ c)).1, ((hz _).smul b.2).mem_cycles m₁.2⟩
        refine (huniq (σ (a • c)) (b * g (σ c)) z' ?_ ((hz _).smul b.2)).trans ?_
        · have h : algebraMap R (R ⊗[k] R) a * (σ c).1 =
              (algebraMap R (R ⊗[k] R) a • σ c : J).1 := rfl
          rw [map_mul, hg, show π b = E (algebraMap R (R ⊗[k] R) a) from hb.trans (by
            rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
              Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]), ← map_mul, h]
          exact (hcot _ _).1 (by rw [map_smul, hσ, algebraMap_smul, hσ])
        · rw [RingHom.id_apply, ← hba]
          rfl }
  have hbij : Function.Bijective ν := by
    refine ⟨(injective_iff_map_eq_zero ν).2 fun c hc => ?_, fun y => ?_⟩
    · obtain ⟨t, rfl⟩ := KaehlerDifferential.fromIdeal_surjective k R c
      have h : (z t).1 ∈ Y.module.toDGModule.boundaries 1 :=
        (QuotientAddGroup.eq_zero_iff (z t)).1 ((hν t).symm.trans hc)
      have hmem := (hz t).mem_sq_of_mem_boundaries h hf hX hY hsurj hM m₁.2 hgen'
        fun c hc => (hkill c hc).1
      rw [← map_zero (KaehlerDifferential.fromIdeal k R), hcot]
      rw [show ((0 : J) : R ⊗[k] R) = 0 from rfl, map_zero, sub_zero, ← hg t]
      exact hmem
    · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨c, hc, hy⟩ := exists_isConnecting_of_quasiIso hf hX hY hY₁ hsurj hM m₁.2 hgen'
        (fun c hc => (hkill c hc).1) y.2
      obtain ⟨-, -, -, a, ha, hda, -⟩ := id hy
      have hcI : π ⟨c, hc⟩ ∈ I :=
        (SemifreeModule.toZeroHomology_mem_ker_iff (algMap f) ⟨c, hc⟩).2 ⟨a, ha, hda⟩
      obtain ⟨t, ht⟩ := hlr.2 (π ⟨c, hc⟩)
      have htJ : t ∈ J := (DFunLike.congr_fun hE t).symm.trans ((congrArg φ ht).trans hcI)
      exact ⟨_, (hν ⟨t, htJ⟩).trans (huniq ⟨t, htJ⟩ ⟨c, hc⟩ y
        (by rw [show E t = π ⟨c, hc⟩ from ht, sub_self]; exact zero_mem _) hy)⟩
  refine ⟨LinearEquiv.ofBijective ν hbij, fun x c m₀ w hm₀ hc hw => ?_⟩
  have hw' : IsConnecting f m₁.1 c.1 w.1 := hw.of_homologous c.2 (by
    have h := QuotientAddGroup.eq.1 hm₀
    exact (neg_add_eq_sub m₀.1 m₁.1) ▸ h)
  refine (hν _).trans
    (huniq ⟨_, KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k x⟩ c w ?_ hw')
  rw [show π c = r x - l x from hc, map_sub, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, one_mul, mul_one, sub_self]
  exact zero_mem _

end DerivedGeometry.SemifreePair
