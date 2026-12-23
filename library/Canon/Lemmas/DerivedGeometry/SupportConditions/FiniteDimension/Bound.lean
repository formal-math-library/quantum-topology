/-
The finite cohomological dimension of admissible groupoids.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.DescentAtPoint
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.DimensionDrop
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.FieldCase
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Localised
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.QuotientModules

/-!
# Finite cohomological dimension

The cohomology of cartesian modules over an admissible nerve vanishes above a bound depending only
on the number of stable generators and on the dimension of the objects, by induction on the
dimension: a module is filtered by the invariant ideals inside the minimal primes, and over each of
them it differs from its push forward from the minimal prime by modules supported in lower
dimension.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions

open NerveModule

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {d n N : ℕ}

/-- The hypothesis of the induction on the dimension: a bound for all admissible nerves of lower
dimension. -/
abbrev IsBoundBelow (d n N : ℕ) : Prop :=
  ∀ U : FintypeCat.{0} ⥤ CommRingCat.{u}, IsAdmissible U d → ringKrullDim (U.obj point) < n →
    ∀ M : NerveModule U, IsCartesian M → ∀ i, N < i → IsZero (((cochains U).obj M).homology i)

/-- Modules supported away from the minimal primes satisfy the bound for lower dimension. -/
theorem IsBoundBelow.isZero_homology_of_support (hN : IsBoundBelow.{u} d n N)
    (hU : IsAdmissible U d) (hA : ringKrullDim (U.obj point) < n + 1) {K : NerveModule U}
    (hK : IsCartesian K)
    (hs : ∀ q ∈ minimalPrimes (U.obj point), ∀ x : (eval U point).obj K, ∃ a ∉ q, a • x = 0)
    {i : ℕ} (hi : N < i) : IsZero (((cochains U).obj K).homology i) := by
  have := hU.isNoetherianRing
  refine isZero_homology_cochains_of_finite hU.nerve hK i fun L j hj hL hfin ↦ ?_
  let J := Module.annihilator (U.obj point) ((eval U point).obj L)
  have hJ : IsInvariant U J := isInvariant_annihilator hL hU.nerve
  have hJq : ∀ q ∈ minimalPrimes (U.obj point), ¬ J ≤ q := fun q hq hle ↦ by
    have := hq.1.1
    obtain ⟨a, ha, haq⟩ := Module.exists_annihilator_notMem q (M := (eval U point).obj L) fun x ↦ by
      obtain ⟨a, ha, hax⟩ := hs q hq ((eval U point).map j x)
      refine ⟨a, ha, injective_eval_map j point ?_⟩
      rw [map_smul, map_zero, hax]
    exact haq (hle ha)
  refine isZero_homology_cochains_of_quotientNerve hJ hL
    (fun a ha x ↦ Module.mem_annihilator.mp ha x)
    (hN _ (hU.quotientNerve hJ) ?_ _ (IsCartesian.extendAlong _ hL) i hi)
  exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq (vertexIdeal_point U J))).trans_lt
    (ringKrullDim_quotient_lt_of_forall_not_le hJq hA)

/-- The bound in the case of reduced objects embedding in the functions on the arrows into a
minimal prime. -/
theorem IsBoundBelow.isZero_homology_of_injective (hN : IsBoundBelow.{u} d n N)
    (hU : IsAdmissible U d) (hA : ringKrullDim (U.obj point) < n + 1)
    [_root_.IsReduced (U.obj point)] (p : Ideal (U.obj point)) [p.IsPrime]
    (hp : p ∈ minimalPrimes (U.obj point))
    (hinj : Function.Injective (markedBase (localizedProj U p.primeCompl) point))
    {M : NerveModule U} (hM : IsCartesian M) {i : ℕ}
    (hi : N + max (n ^ 2 + 1) (d ^ 2 + 2) + 1 < i) : IsZero (((cochains U).obj M).homology i) := by
  have := hU.isNoetherianRing
  let ρ := localizedProj U p.primeCompl
  let Q := (restrictAlong ρ).obj (extendAlong ρ M)
  let ε := toPushCycles hM (extendAlongHom ρ M)
  have hρ : IsVertexwise ρ := isVertexwise_localizedProj U p.primeCompl
  have hflat : ∀ T, (ρ.app T).hom.Flat := flat_localizedProj
  have hX : ∀ j, IsCartesian ((pushComplex Q).X j) := fun j ↦
    isCartesian_push (of (Fin (j + 1))) ((eval U (of (Fin (j + 1)))).obj Q) hU.nerve
  have hZ : IsCartesian ((pushComplex Q).cycles 0) :=
    IsCartesian.cycles hU.nerve _ (hX 0) (hX 1)
  -- every minimal prime is in the image of the marked arrows
  have himage : ∀ q ∈ minimalPrimes (U.obj point), ∃ P : Ideal ((markedNerve ρ).obj point),
      P.IsPrime ∧ P.comap (baseHom (markedBaseNat ρ) point).hom = q :=
    fun q hq ↦ Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective hinj q hq
  refine isZero_homology_cochains_of_descent (Q := Q) ε (N := N) (r := n ^ 2 + 1) (c := d ^ 2 + 2)
    (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun j i hi ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) i hi
  · refine hN.isZero_homology_of_support hU hA (IsCartesian.kernel hU.nerve hM hZ ε)
      (fun q hq x ↦ ?_) hi
    obtain ⟨P, hP, rfl⟩ := himage q hq
    exact exists_notMem_smul_kernel_eq_zero hM hρ hU.nerve hflat P x
  · refine hN.isZero_homology_of_support hU hA (IsCartesian.cokernel hM hZ ε)
      (fun q hq x ↦ ?_) hi
    obtain ⟨P, hP, rfl⟩ := himage q hq
    exact exists_notMem_smul_cokernel_eq_zero hM hρ hU.nerve hflat P x
  · refine hN.isZero_homology_of_support hU hA (IsCartesian.homology hU.nerve _ hX (j + 1))
      (fun q hq x ↦ ?_) hi
    obtain ⟨P, hP, rfl⟩ := himage q hq
    exact exists_notMem_smul_homology_eval_eq_zero hM hρ hU.nerve hflat P j.succ_pos x
  · exact isZero_cochains_homology_pushComplex_of_height_le hM hρ hU.nerve hflat
      (fun q _ ↦ Ideal.height_le_of_ringKrullDim_lt hA q) hj
  · -- the restricted groupoid
    have hL := isField_localizedNerve_point p hp
    have := hU.charZero_localizedNerve p
    have := hU.isReduced_localizedNerve p hL
    obtain ⟨k, _, _, f, hf, he⟩ := hU.base_localizedNerve p
    let _ : Algebra k ((localizedNerve U p.primeCompl).obj point) := f.toAlgebra
    have : Algebra.EssFiniteType k ((localizedNerve U p.primeCompl).obj point) := hf
    have := isNoetherianRing_pointPairs (U := localizedNerve U p.primeCompl) hL
      (fun a ↦ RingHom.congr_fun he a)
    obtain ⟨w, hgen, hst⟩ := hU.hasStableGenerators_localizedNerve p
    rw [cochains_restrictAlong]
    exact isZero_homology_cochains_of_field (hU.nerve.localizedNerve hL) hL w hgen hst _
      (hM.extendAlong ρ) (by omega)

/-- The objects of a quotient embed in the arrows into a minimal prime, when the ideal is the
kernel of the map to the arrows into that prime. -/
theorem injective_markedBase_quotientNerve {J q : Ideal (U.obj point)} [q.IsPrime]
    (hinv : IsInvariant U J) (hle : J ≤ q)
    (hker : ∀ {L C : CommRingCat.{u}} (f : U.obj point ⟶ L) (g : U.obj (of (Fin 2)) ⟶ C)
      (g' : L ⟶ C) (l : L →+* q.ResidueField), l.comp f.hom = algebraMap _ _ →
      IsPushout (U.map (vertex (1 : of (Fin 2)))) f g g' →
        ∀ a, g ((U.map (vertex (0 : of (Fin 2)))).hom a) = 0 → a ∈ J)
    (hπ : Function.Surjective ((quotientProj U J).app point))
    [(q.map ((quotientProj U J).app point).hom).IsPrime] :
    Function.Injective (markedBase (localizedProj (quotientNerve U J)
      (q.map ((quotientProj U J).app point).hom).primeCompl) point) := by
  let U' := quotientNerve U J
  let π : U.obj point ⟶ U'.obj point := (quotientProj U J).app point
  let q' := q.map π.hom
  let ρ := localizedProj U' q'.primeCompl
  let e : of (Fin 2) ⟶ (appendRight point).obj point :=
    homMk ![Sum.inl PUnit.unit, Sum.inr PUnit.unit]
  let e' : (appendRight point).obj point ⟶ of (Fin 2) :=
    homMk (Sum.elim (fun _ ↦ 0) fun _ ↦ 1)
  have hC : IsPushout (U'.map (vertex (1 : of (Fin 2)))) (ρ.app point)
      (U'.map e ≫ markedLeft ρ point) (markedRight ρ point) := by
    refine (isPushout_marked ρ point).of_iso (Iso.refl _)
      (U'.mapIso (Iso.mk e' e (FintypeCat.hom_ext _ _ fun x ↦ by rcases x with x | x <;> rfl)
        (FintypeCat.hom_ext _ _ fun x ↦ by fin_cases x <;> rfl))) (Iso.refl _) (Iso.refl _)
      ?_ (by simp) ?_ (by simp)
    · rw [Functor.mapIso_hom, Iso.refl_hom, Category.id_comp, ← U'.map_comp]
      exact congrArg U'.map (FintypeCat.hom_ext _ _ fun _ ↦ rfl)
    · rw [Functor.mapIso_hom, Iso.refl_hom, Category.comp_id, ← Category.assoc, ← U'.map_comp,
        show e' ≫ e = 𝟙 _ from FintypeCat.hom_ext _ _ fun x ↦ by rcases x with x | x <;> rfl,
        U'.map_id, Category.id_comp]
  let resLift : U'.obj point →+* q.ResidueField :=
    Ideal.Quotient.lift _ (algebraMap (U.obj point) q.ResidueField) fun a ha ↦
      Ideal.algebraMap_residueField_eq_zero.2 (hle ((vertexIdeal_point U J).le ha))
  have hunit : ∀ y : vertexSubmonoid U' q'.primeCompl point, IsUnit (resLift y) := fun ⟨y, hy⟩ ↦ by
    rw [vertexSubmonoid_point] at hy
    obtain ⟨b, rfl⟩ := hπ y
    refine IsUnit.mk0 _ fun h0 ↦ hy ?_
    exact Ideal.mem_map_of_mem π.hom
      (Ideal.algebraMap_residueField_eq_zero.1 (h0 : algebraMap _ q.ResidueField b = 0))
  let l : (localizedNerve U' q'.primeCompl).obj point →+* q.ResidueField :=
    IsLocalization.lift (S := Localization (vertexSubmonoid U' q'.primeCompl point)) hunit
  have hl : ∀ y, l (ρ.app point y) = resLift y := fun y ↦
    IsLocalization.lift_eq (S := Localization (vertexSubmonoid U' q'.primeCompl point)) hunit y
  have hsq := (hinv.isPushout_quotientProj (T := of (Fin 2)) (1 : Fin 2)).paste_vert hC
  refine (injective_iff_map_eq_zero _).2 fun a' ha' ↦ ?_
  obtain ⟨a, rfl⟩ := hπ a'
  refine Ideal.Quotient.eq_zero_iff_mem.2 ((vertexIdeal_point U J).symm ▸ ?_)
  have hcomp : l.comp (π ≫ ρ.app point).hom = algebraMap (U.obj point) q.ResidueField := by
    refine RingHom.ext fun b ↦ ?_
    refine Eq.trans (congrArg l (ConcreteCategory.comp_apply π (ρ.app point) b)) ?_
    exact (hl (π b)).trans (Ideal.Quotient.lift_mk _ _ _)
  refine hker (π ≫ ρ.app point) _ _ l hcomp hsq a ?_
  refine Eq.trans ?_ ha'
  have h₁ : U.map (vertex (0 : of (Fin 2))) ≫ (quotientProj U J).app (of (Fin 2)) ≫
        U'.map e ≫ markedLeft ρ point = π ≫ markedBase ρ point := by
    rw [(quotientProj U J).naturality_assoc, markedBase, ← U'.map_comp_assoc]
    rfl
  exact congr($h₁ a)

/-- The bound for the next dimension. -/
theorem IsBoundBelow.succ (hN : IsBoundBelow.{u} d n N) :
    IsBoundBelow.{u} d (n + 1) (N + max (n ^ 2 + 1) (d ^ 2 + 2) + 1) := by
  intro U hU hA M hM i hi
  have := hU.isNoetherianRing
  choose I hI using fun q : minimalPrimes (U.obj point) ↦
    haveI := q.2.1.1
    hU.exists_invariant_le q.1
  have hfin := minimalPrimes.finite_of_isNoetherianRing (U.obj point)
  let := hfin.fintype
  let s : List (Ideal (U.obj point)) := (Finset.univ : Finset (minimalPrimes (U.obj point))).toList.map I
  obtain ⟨m, hm⟩ := IsNoetherianRing.isNilpotent_nilradical (U.obj point)
  have hprod : (List.replicate m s).flatten.prod = ⊥ := by
    rw [List.prod_flatten, List.map_replicate, List.prod_replicate]
    refine le_bot_iff.1 ((Ideal.pow_right_mono ?_ m).trans hm.le)
    rw [nilradical, Ideal.zero_eq_bot, ← Ideal.sInf_minimalPrimes]
    refine le_sInf fun q hq ↦ (Ideal.le_of_dvd (List.dvd_prod ?_)).trans (hI ⟨q, hq⟩).2.1
    exact List.mem_map.2 ⟨⟨q, hq⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
  have hmem : ∀ J ∈ (List.replicate m s).flatten, ∃ q, I q = J := fun J hJ ↦ by
    obtain ⟨l, hl, hJl⟩ := List.mem_flatten.1 hJ
    rw [List.eq_of_mem_replicate hl] at hJl
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hJl
    exact ⟨q, rfl⟩
  refine isZero_homology_cochains_of_prod hU.nerve i (List.replicate m s).flatten
    (fun J hJ ↦ by obtain ⟨q, rfl⟩ := hmem J hJ; exact (hI q).1) (fun J hJ K hK hJK ↦ ?_) hM
    (by rw [hprod]; rintro a rfl x; exact zero_smul _ x)
  obtain ⟨⟨q, hq⟩, rfl⟩ := hmem J hJ
  have := hq.1.1
  obtain ⟨hinv, hle, hrad, hker⟩ := hI ⟨q, hq⟩
  let J := I ⟨q, hq⟩
  let U' := quotientNerve U J
  let π : U.obj point ⟶ U'.obj point := (quotientProj U J).app point
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hJπ : RingHom.ker π.hom = J := (Ideal.mk_ker).trans (vertexIdeal_point U J)
  have hred : _root_.IsReduced (U'.obj point) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 ((vertexIdeal_point U J).symm ▸ hrad)
  let q' := q.map π.hom
  have : q'.IsPrime := Ideal.map_isPrime_of_surjective hπ (hJπ.trans_le hle)
  have hq' : q'.comap π.hom = q := by
    rw [Ideal.comap_map_of_surjective _ hπ, ← RingHom.ker_eq_comap_bot, hJπ, sup_eq_left]
    exact hle
  have hmin : q' ∈ minimalPrimes (U'.obj point) := by
    refine ⟨⟨inferInstance, bot_le⟩, fun r hr hrq ↦ ?_⟩
    have := hr.1
    have h₁ : q ≤ r.comap π.hom :=
      hq.2 ⟨inferInstance, bot_le⟩ ((Ideal.comap_mono hrq).trans hq'.le)
    exact Ideal.map_le_iff_le_comap.2 h₁
  refine isZero_homology_cochains_of_quotientNerve hinv hK hJK
    (hN.isZero_homology_of_injective (hU.quotientNerve hinv) ?_ q' hmin ?_
      (hK.extendAlong _) hi)
  · exact (ringKrullDim_le_of_surjective π.hom hπ).trans_lt hA
  exact injective_markedBase_quotientNerve hinv hle (fun f g g' ↦ hker f g g') hπ

/-- Nerves whose objects have dimension below zero have no cohomology. -/
theorem isBoundBelow_zero (d : ℕ) : IsBoundBelow.{u} d 0 0 := by
  intro U hU hA M hM i _
  refine isZero_homology_cochains_of_top hM (fun a _ x ↦ ?_) i
  have : Subsingleton (U.obj point) := by
    by_contra h
    rw [not_subsingleton_iff_nontrivial] at h
    exact (ringKrullDim_nonneg_of_nontrivial).not_gt hA
  rw [← one_smul (U.obj point) x, Subsingleton.elim (1 : U.obj point) 0, zero_smul, smul_zero]

/-- A bound on the cohomological dimension of admissible nerves by the number of stable generators
and the dimension of the objects. -/
theorem exists_isBoundBelow (d n : ℕ) : ∃ N, IsBoundBelow.{u} d n N := by
  induction n with
  | zero => exact ⟨0, isBoundBelow_zero d⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨_, hN.succ⟩

/-- The cohomology of cartesian modules over an admissible nerve vanishes above some degree. -/
theorem IsAdmissible.exists_bound (hU : IsAdmissible U d) :
    ∃ N, ∀ M : NerveModule U, IsCartesian M → ∀ i, N < i →
      IsZero (((cochains U).obj M).homology i) := by
  obtain ⟨k, _, _, f, hf, -⟩ := hU.base
  let _ : Algebra k (U.obj point) := f.toAlgebra
  have : Algebra.FiniteType k (U.obj point) := hf
  obtain ⟨n, hn⟩ := Algebra.FiniteType.exists_ringKrullDim_lt (A := U.obj point) k
  exact (exists_isBoundBelow d n).imp fun N hN ↦ hN U hU hn

end DerivedGeometry.SupportConditions
