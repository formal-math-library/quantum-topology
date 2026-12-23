import Canon.AlgebraicGeometry.Group.KacMoody.FlagVariety
import Canon.Lemmas.ComplementaryLemmas.KacMoody.BruhatDecomposition
import Canon.Lemmas.ComplementaryLemmas.KacMoody.IntegralA1
import Canon.Lemmas.ComplementaryLemmas.ZariskiPoints
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Tests of the flag variety of a Kac–Moody group

* Two points `gB` and `hB` are equal if and only if `g⁻¹ h` lies in the Borel subgroup.
* Every point comes from the group locally, and over a local ring it comes from the group.
* The flag variety of `SL₂` is the projective line.
* The flag variety of a torus is a point.
* The Bruhat decomposition.
-/

namespace ComplementaryLemmas.FlagVarietySanity

universe u

open CategoryTheory KacMoodyRootDatum Opposite MatrixGroups LinearAlgebra.Projectivization

variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X} (G : IntegralKacMoodyGroup.{u} D)
  {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

/-- Two points `gB` and `hB` are equal if and only if `g⁻¹ h` lies in the Borel subgroup. -/
theorem toKacMoodyFlagVariety_eq_iff (g h : (G.baseChange k).obj A) :
    toKacMoodyFlagVariety G k g = toKacMoodyFlagVariety G k h ↔
      g⁻¹ * h ∈ G.baseChangeBorel k A := by
  constructor
  · intro hgh
    obtain ⟨s, hs, hgh⟩ := exists_map_eq_of_toSheafify_eq _ hgh
    refine (G.mem_borel _).2 fun f hf ↦ ?_
    refine Module.eq_zero_of_isLocalized_span s hs (fun r ↦ Localization.Away r.1)
      (fun r ↦ Algebra.linearMap A (Localization.Away r.1)) _ fun r ↦ ?_
    have h1 := QuotientGroup.eq.1 (congrArg ULift.down (hgh r r.2))
    rw [← map_inv, ← map_mul] at h1
    have h2 := congrArg (· f)
      (G.value_map ((forget₂ _ CommRingCat).map (toLocalizationAway r.1)) (g⁻¹ * h))
    exact h2.symm.trans ((G.mem_borel _).1 h1 f hf)
  · intro hgh
    exact congrArg (DFunLike.coe _) (congrArg ULift.up (QuotientGroup.eq.2 hgh))

/-- Every point of the flag variety comes from the group on basic opens that cover. -/
theorem exists_toKacMoodyFlagVariety_eq_map
    (x : (kacMoodyFlagVariety G k).obj.obj (op (op A))) : ∃ s : Set A, Ideal.span s = ⊤ ∧
      ∀ r ∈ s, ∃ g : (G.baseChange k).obj (.of k (Localization.Away r)),
        toKacMoodyFlagVariety G k g =
          (kacMoodyFlagVariety G k).obj.map (toLocalizationAway r).op.op x := by
  obtain ⟨s, hs, h⟩ := exists_toSheafify_eq_map _ x
  refine ⟨s, hs, fun r hr ↦ ?_⟩
  obtain ⟨⟨y⟩, hy⟩ := h r hr
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨g, hy⟩

/-- Over a local ring every point of the flag variety comes from the group. -/
theorem toKacMoodyFlagVariety_surjective [IsLocalRing A] :
    Function.Surjective (toKacMoodyFlagVariety G k (A := A)) := by
  intro x
  obtain ⟨⟨g⟩, rfl⟩ := (toSheafify_bijective (DerivedGeometry.zariskiTopology k)
    _ (X := op (op A))
    fun _ ↦ eq_top_of_mem_zariskiTopology).2 x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  exact ⟨g, rfl⟩

/-- The flag variety of `SL₂` is the projective line: over a field its points are the lines in the
plane, and `gB` is the line spanned by the first column of `g`. -/
theorem exists_equiv_projectivization (K : Type u) [Field K] :
    ∃ e : (kacMoodyFlagVariety TypeA1.integral K).obj.obj (op (op (.of K K))) ≃ ℙ K (Fin 2 → K),
      ∀ g : SL(2, K), (e (toKacMoodyFlagVariety TypeA1.integral K (A := .of K K) g)).submodule =
        Submodule.span K {fun i ↦ g i 0} := by
  let p : SL(2, K) → _ := toKacMoodyFlagVariety TypeA1.integral K (A := .of K K)
  have hp : Function.Surjective p := toKacMoodyFlagVariety_surjective (A := .of K K) _
  have hdet (g : SL(2, K)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
    (Matrix.det_fin_two _).symm.trans g.2
  have h0 (g : SL(2, K)) : (fun i ↦ g i 0) ≠ 0 := fun h ↦ by
    simpa [show g 0 0 = 0 from congrFun h 0, show g 1 0 = 0 from congrFun h 1] using hdet g
  let q (g : SL(2, K)) : ℙ K (Fin 2 → K) := .mk K _ (h0 g)
  have hpq (g h : SL(2, K)) : p g = p h ↔ q g = q h := by
    refine (toKacMoodyFlagVariety_eq_iff (k := K) (A := .of K K) TypeA1.integral g h).trans ?_
    have key : (g⁻¹ * h) 1 0 = g 0 0 * h 1 0 - g 1 0 * h 0 0 := by
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply]
      ring
    change (g⁻¹ * h) 1 0 = 0 ↔ _
    rw [Projectivization.mk_eq_mk_iff', key]
    simp only [funext_iff, Fin.forall_fin_two, Pi.smul_apply, smul_eq_mul]
    refine ⟨fun hgh ↦ ⟨g 0 0 * h 1 1 - g 1 0 * h 0 1, ?_, ?_⟩, fun ⟨t, ht, ht'⟩ ↦ ?_⟩
    · linear_combination g 0 0 * hdet h + h 0 1 * hgh
    · linear_combination g 1 0 * hdet h + h 1 1 * hgh
    · rw [← ht, ← ht']
      ring
  have hq : Function.Surjective q := by
    intro y
    induction y using Projectivization.ind with
    | h v hv =>
      obtain ⟨g, hg⟩ := (Semifield.isCoprime_iff.2 (by
        by_contra! h
        exact hv (funext (Fin.forall_fin_two.2 h)))).exists_SL2_col (a := v 0) (b := v 1) 0
      exact ⟨g, (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by
        ext i
        fin_cases i <;> simp [hg]⟩⟩
  refine ⟨.ofBijective (fun x ↦ q (Function.surjInv hp x)) ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩, fun g ↦ ?_⟩
  · have := (hpq _ _).2 h
    rwa [Function.surjInv_eq hp, Function.surjInv_eq hp] at this
  · obtain ⟨g, rfl⟩ := hq y
    exact ⟨p g, (hpq _ _).1 (Function.surjInv_eq hp _)⟩
  · change (q (Function.surjInv hp (p g))).submodule = _
    rw [(hpq _ g).1 (Function.surjInv_eq hp _), Projectivization.submodule_mk]

/-- The flag variety of a torus is a point. -/
theorem nonempty_unique [IsEmpty I] (A : CommAlgCat.{u} k) :
    Nonempty (Unique ((kacMoodyFlagVariety G k).obj.obj (op (op A)))) := by
  have hB (g : D.MinimalKacMoodyGroup ℚ) : g ∈ MinimalKacMoody.borel D ℚ := by
    induction g using MinimalKacMoody.induction_on with
    | torus t => exact Subgroup.mem_sup_left ⟨t, rfl⟩
    | rootHom s i a => exact isEmptyElim i
    | mul g h hg hh => exact mul_mem hg hh
  refine ⟨⟨⟨toKacMoodyFlagVariety G k 1⟩, fun x ↦ (subsingleton_sheafify _ _ ?_ _).elim _ _⟩⟩
  refine fun A' ↦ ⟨fun ⟨x⟩ ⟨y⟩ ↦ congrArg ULift.up ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  refine QuotientGroup.eq.2 ((G.mem_borel _).2 fun f hf ↦ ?_)
  rw [show f = 0 from Subtype.ext (funext fun g ↦ hf g (hB g)), map_zero]

/-- The Bruhat decomposition: every point over a field lies in the orbit `B w B / B` of exactly one
element `w` of the Weyl group. -/
theorem existsUnique_weyl {K : Type u} [Field K] (S : D.TitsSystem K (G.functor.obj (.of K)))
    (hS : S.borel = G.borel (.of K)) (x : (kacMoodyFlagVariety G K).obj.obj (op (op (.of K K)))) :
    ∃! w, ∃ n, S.toWeyl n = w ∧
      ∃ b ∈ S.borel, x = toKacMoodyFlagVariety G K (A := .of K K) (b * n.1) := by
  let p (g : G.functor.obj (.of K)) := toKacMoodyFlagVariety G K (A := .of K K) g
  have hp (g h : G.functor.obj (.of K)) : p g = p h ↔ g⁻¹ * h ∈ S.borel :=
    hS ▸ toKacMoodyFlagVariety_eq_iff G (A := .of K K) g h
  obtain ⟨g, rfl⟩ : ∃ g, p g = x := toKacMoodyFlagVariety_surjective (A := .of K K) G x
  refine (existsUnique_congr fun w ↦ exists_congr fun n ↦ and_congr_right fun _ ↦ ?_).1
    (BruhatDecomposition.existsUnique_mem_cell S g)
  refine DoubleCoset.mem_doubleCoset.trans (exists_congr fun b ↦ and_congr_right fun _ ↦ ?_)
  refine Iff.trans ⟨?_, fun h ↦ ⟨_, inv_mem h, by group⟩⟩ (hp g (b * n)).symm
  rintro ⟨c, hc, rfl⟩
  rw [mul_inv_rev, inv_mul_cancel_right]
  exact inv_mem hc

end ComplementaryLemmas.FlagVarietySanity
