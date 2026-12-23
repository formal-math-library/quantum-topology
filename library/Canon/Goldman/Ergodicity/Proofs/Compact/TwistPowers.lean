/-
Sets invariant under a Dehn twist and the twists by closures of powers.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.PowerClosure
import Canon.Lemmas.WittenVolume.GroupOrbits
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Twists along a generator and sets invariant under their powers

Let `π` be a surface group with standard generators given by `e`.  The Dehn twist along `a i` is
the automorphism that sends `b i` to `b i * a i` and fixes the other generators.  More generally
`b i` may be multiplied by any element commuting with the value of `a i`.  A set of classes that
is invariant up to null sets under a power of the Dehn twist agrees almost everywhere with one
that is exactly invariant under the twists by the closure of the powers of the value of `a i`.
Other curves are the first generators of other isomorphisms `e`.

## Main results

* `Goldman.CompactErgodicity.lift_update_mul_freeRelator`: twists keep the relation.
* `Goldman.CompactErgodicity.exists_dehnTwist`: the Dehn twist as an automorphism.
* `Goldman.CompactErgodicity.exists_ae_eq_twist_invariant`: exact invariance under the closures.
-/

open Filter Function MeasureTheory Set WittenVolume
open CharacterVariety (HomConj)
open scoped Topology commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity

variable {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g) {G : Type*} [Group G]

omit [Group π] in
/-- Multiplying one generator by an element commuting with its partner keeps the value of the
relator. -/
theorem lift_update_mul_freeRelator {y : Fin g ⊕ Fin g → G} (i : Fin g) {k : G}
    (h : Commute (y (.inl i)) k) :
    FreeGroup.lift (update y (.inr i) (y (.inr i) * k)) (freeRelator g) =
      FreeGroup.lift y (freeRelator g) := by
  have key : ∀ j, ⁅update y (.inr i) (y (.inr i) * k) (.inl j),
      update y (.inr i) (y (.inr i) * k) (.inr j)⁆ = ⁅y (.inl j), y (.inr j)⁆ := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp only [update_self, update_of_ne Sum.inl_ne_inr, commutatorElement_def, mul_inv_rev,
        mul_assoc]
      rw [← mul_assoc k (y (.inl j))⁻¹, ← (h.inv_left).eq, mul_assoc, mul_inv_cancel_left]
    · simp [hj]
  generalize update y (.inr i) (y (.inr i) * k) = y' at key ⊢
  rw [freeRelator, map_commutatorPrefix, map_commutatorPrefix]
  simp [commutatorPrefix, key]

/-- The values of a composite with an endomorphism of the surface group. -/
theorem genValues_comp (φ : π →* G) (τ : π →* π) :
    genValues e (φ.comp τ) = φ ∘ genValues e τ :=
  rfl

/-- **The Dehn twist along `a i`**: an automorphism fixing the generators other than `b i`, which
it sends to `b i * a i`, so that composing with it multiplies the value of `b i` by that of
`a i`. -/
theorem exists_dehnTwist (i : Fin g) :
    ∃ τ : MulAut π, genValues e τ.toMonoidHom = update (genValues e (MonoidHom.id π)) (.inr i)
      (genValues e (MonoidHom.id π) (.inr i) * genValues e (MonoidHom.id π) (.inl i)) := by
  set y := genValues e (MonoidHom.id π)
  have hy := lift_genValues_freeRelator e (MonoidHom.id π)
  let tw : π → π := fun k => y (.inr i) * k
  have h1 : FreeGroup.lift (update y (.inr i) (tw (y (.inl i)))) (freeRelator g) = 1 :=
    (lift_update_mul_freeRelator i (Commute.refl _)).trans hy
  have h2 : FreeGroup.lift (update y (.inr i) (tw (y (.inl i))⁻¹)) (freeRelator g) = 1 :=
    (lift_update_mul_freeRelator i (Commute.refl _).inv_right).trans hy
  set f := homOfValues e _ h1 with hf
  set f' := homOfValues e _ h2 with hf'
  have hval : ∀ (φ : π →* π) s, φ (y s) = genValues e φ s := fun φ s => rfl
  have hinv : ∀ {k l : π} {p q : π →* π}, genValues e p = update y (.inr i) (tw k) →
      genValues e q = update y (.inr i) (tw l) → k * p l = 1 → p.comp q = MonoidHom.id π := by
    intro k l p q hp hq hkl
    refine genValues_injective e (funext fun s => ?_)
    rw [genValues_comp, hq]
    rcases eq_or_ne s (.inr i) with rfl | hs
    · simp [tw, hval, hp, mul_assoc, hkl, y]
    · simp [hs, hval, hp, y]
  have hfa : f (y (.inl i)) = y (.inl i) := by
    rw [hval, hf, genValues_homOfValues, update_of_ne Sum.inl_ne_inr]
  have hf'a : f' (y (.inl i)) = y (.inl i) := by
    rw [hval, hf', genValues_homOfValues, update_of_ne Sum.inl_ne_inr]
  refine ⟨MonoidHom.toMulEquiv f f' ?_ ?_, ?_⟩
  · exact hinv (genValues_homOfValues e _ h2) (genValues_homOfValues e _ h1)
      (by rw [hf'a, inv_mul_cancel])
  · exact hinv (genValues_homOfValues e _ h1) (genValues_homOfValues e _ h2)
      (by rw [map_inv, hfa, mul_inv_cancel])
  · exact genValues_homOfValues e _ h1

/-- Composing with the `m`-th power of the Dehn twist multiplies the value of `b i` by the `m`-th
power of that of `a i`. -/
theorem genValues_comp_dehnTwist_pow {i : Fin g} {τ : MulAut π}
    (hτ : genValues e τ.toMonoidHom = update (genValues e (MonoidHom.id π)) (.inr i)
      (genValues e (MonoidHom.id π) (.inr i) * genValues e (MonoidHom.id π) (.inl i)))
    (m : ℕ) (φ : π →* G) :
    genValues e (φ.comp (τ ^ m).toMonoidHom) =
      update (genValues e φ) (.inr i) (genValues e φ (.inr i) * genValues e φ (.inl i) ^ m) := by
  have hone : ∀ ψ : π →* G, genValues e (ψ.comp τ.toMonoidHom) =
      update (genValues e ψ) (.inr i) (genValues e ψ (.inr i) * genValues e ψ (.inl i)) :=
    fun ψ => by
      rw [genValues_comp, hτ, comp_update, map_mul]
      rfl
  induction m with
  | zero =>
    simp only [pow_zero, mul_one, update_eq_self]
    rfl
  | succ m ih =>
    rw [pow_succ, show φ.comp (MulEquiv.toMonoidHom (τ ^ m * τ)) =
      (φ.comp (τ ^ m).toMonoidHom).comp τ.toMonoidHom from rfl, hone, ih]
    simp [mul_assoc, pow_succ]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

/-- **Exact invariance under the closures of powers.**  Let composition with `σ` multiply the
value of `b i` by the `m`-th power of that of `a i` and preserve a finite measure on the classes.
A measurable set invariant under it up to null sets agrees almost everywhere with a measurable
set that does not tell `φ` from `ψ` when `ψ` comes from `φ` by multiplying the value of `b i` by
an element of the closure of the powers of the `m`-th power of the value of `a i`. -/
theorem exists_ae_eq_twist_invariant {i : Fin g} {m : ℕ} {σ : MulAut π}
    (hσ : ∀ φ : π →* G, genValues e (φ.comp σ.toMonoidHom) =
      update (genValues e φ) (.inr i) (genValues e φ (.inr i) * genValues e φ (.inl i) ^ m))
    {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G))}
    (hfin : ν univ < ⊤) :
    letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ν.map (HomConj.comap σ) = ν → ∀ A : Set (HomConj π G), MeasurableSet A →
      HomConj.comap σ ⁻¹' A =ᵐ[ν] A → ∃ B, MeasurableSet B ∧ B =ᵐ[ν] A ∧
        ∀ φ ψ : π →* G, ∀ k ∈ closure (range fun n : ℕ => (genValues e φ (.inl i) ^ m) ^ n),
          genValues e ψ = update (genValues e φ) (.inr i) (genValues e φ (.inr i) * k) →
            (HomConj.mk ψ ∈ B ↔ HomConj.mk φ ∈ B) := by
  let _ := homTopology π G
  let _ : TopologicalSpace (HomConj π G) := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  intro hmap A hA hinv
  let _ : MeasurableSpace (ConjOrbits (Fin g × Fin 2) G) := borel _
  have : BorelSpace (ConjOrbits (Fin g × Fin 2) G) := ⟨rfl⟩
  have := secondCountableTopology_conjOrbits (G := G) (Fin g × Fin 2)
  -- the twist of a tuple by an element, and by the power of its own curve
  let c : (Fin g × Fin 2 → G) → G := fun y => y (i, 0) ^ m
  let act : C(G × (Fin g × Fin 2 → G), Fin g × Fin 2 → G) :=
    ⟨fun p => update p.2 (i, 1) (p.2 (i, 1) * p.1),
      continuous_snd.update _ (((continuous_apply _).comp continuous_snd).mul continuous_fst)⟩
  let tw : ConjOrbits (Fin g × Fin 2) G → ConjOrbits (Fin g × Fin 2) G :=
    Quotient.map (fun y => act (c y, y)) fun y y' ⟨k, hk⟩ => ⟨k, by
      funext p
      have h := fun q => congrFun hk q
      rcases eq_or_ne p (i, 1) with rfl | hp
      · simp only [act, c, ContinuousMap.coe_mk, update_self, ← h, conj_pow]
        group
      · simp [act, hp, h]⟩
  have htw : ∀ y, tw (conjOrbit y) = conjOrbit (act (c y, y)) := fun y => rfl
  let f : HomConj π G → ConjOrbits (Fin g × Fin 2) G := toOrbit e
  have hf : MeasurableEmbedding f := (isClosedEmbedding_toOrbit e).measurableEmbedding
  have hcomm : ∀ z, f (HomConj.comap σ z) = tw (f z) := fun z => by
    induction z using Quotient.inductionOn with | _ φ => ?_
    show conjOrbit (genTuple e (φ.comp σ.toMonoidHom)) = conjOrbit _
    congr 1
    funext p
    obtain ⟨j, l⟩ := p
    fin_cases l <;> rcases eq_or_ne j i with rfl | hj <;>
      simp_all [genTuple, act, c]
  have htwc : Continuous tw := by
    refine (continuous_conjOrbit.comp ?_).quotient_lift _
    exact act.continuous.comp (((continuous_apply _).pow m).prodMk continuous_id)
  have hσm : Measurable (HomConj.comap (G := G) σ) := by
    refine Continuous.measurable ?_
    rw [continuous_coinduced_dom]
    show Continuous fun φ : π →* G => HomConj.mk (φ.comp σ.toMonoidHom)
    exact continuous_coinduced_rng.comp (continuous_induced_rng.2 (continuous_pi fun γ =>
      (continuous_apply (σ γ)).comp (continuous_induced_dom (f := fun ψ : π →* G => (ψ : π → G)))))
  let μ := ν.map f
  have : IsFiniteMeasure μ := ⟨by rwa [hf.map_apply, preimage_univ]⟩
  have hpres : MeasurePreserving tw μ μ := by
    refine ⟨htwc.measurable, ?_⟩
    rw [Measure.map_map htwc.measurable hf.measurable,
      show tw ∘ f = f ∘ HomConj.comap σ from funext fun z => (hcomm z).symm,
      ← Measure.map_map hf.measurable hσm, hmap]
  have hA' : tw ⁻¹' (f '' A) =ᵐ[μ] f '' A := by
    refine eventuallyEq_set.2 (hf.ae_map_iff.2 ?_)
    filter_upwards [eventuallyEq_set.1 hinv] with z hz
    rw [mem_preimage, ← hcomm, hf.injective.mem_set_image, hf.injective.mem_set_image]
    exact hz
  obtain ⟨B, hB, hBA, hBinv⟩ := exists_ae_eq_invariant_closure_powers (Y := Fin g × Fin 2 → G)
    (q := ⟨conjOrbit, continuous_conjOrbit⟩) (c := c) (act := act) hpres
    (fun y => by simp [act]) (fun n y k hk => by
      have hck : Commute (c y) k := by
        refine closure_minimal (t := {k | c y * k = k * c y}) ?_
          (isClosed_eq (continuous_const_mul _) (continuous_mul_const _)) hk
        rintro _ ⟨j, rfl⟩
        exact ((Commute.refl (c y)).pow_right j).eq
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply', ih]
        show tw (conjOrbit _) = conjOrbit _
        rw [htw]
        congr 1
        have hc : c (act (c y ^ n * k, y)) = c y := by simp [c, act]
        rw [hc]
        have he : c y ^ n * k * c y = c y ^ (n + 1) * k := by
          rw [mul_assoc, ← hck.eq, ← mul_assoc, ← pow_succ]
        simp [act, mul_assoc, ← he])
    (hf.measurableSet_image.2 hA) hA'
  refine ⟨f ⁻¹' B, hf.measurable hB, ?_, fun φ ψ k hk hψ => ?_⟩
  · refine eventuallyEq_set.2 ?_
    filter_upwards [hf.ae_map_iff.1 (eventuallyEq_set.1 hBA)] with z hz
    rw [mem_preimage, hz, hf.injective.mem_set_image]
  · have h := hBinv (genTuple e φ) k (by simpa [c, genTuple] using hk)
    have hgt : genTuple e ψ = act (k, genTuple e φ) := by
      funext p
      obtain ⟨j, l⟩ := p
      fin_cases l <;> rcases eq_or_ne j i with rfl | hj <;> simp_all [genTuple, act]
    show conjOrbit (genTuple e ψ) ∈ B ↔ conjOrbit (genTuple e φ) ∈ B
    rw [hgt]
    exact h

end Goldman.CompactErgodicity
