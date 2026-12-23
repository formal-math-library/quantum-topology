/-
Generic faithful flatness and its spreading by translations.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Flatness.GenericFreeness
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.FiniteType

/-!
# Generic faithful flatness

An injective map of finite type out of a reduced Noetherian ring is faithfully flat over some
non-empty open set. If two base changes of the map agree, and the translates of the open set by
the first meet every fibre of the second, then the map is faithfully flat everywhere.

## Main results

* `RingHom.exists_faithfullyFlat_awayMap`: generic faithful flatness.
* `CommRingCat.faithfullyFlat_of_isPushout_of_awayMap`: spreading by translations.
-/

open CategoryTheory Limits

universe u

namespace RingHom

variable {B G : Type u} [CommRing B] [CommRing G]

/-- An injective map of finite type out of a reduced Noetherian ring is faithfully flat over some
non-empty basic open set. -/
theorem exists_faithfullyFlat_awayMap [IsNoetherianRing B] [IsReduced B] [Nontrivial B]
    (φ : B →+* G) (hinj : Function.Injective φ) (hft : φ.FiniteType) :
    ∃ f : B, f ≠ 0 ∧ (Localization.awayMap φ f).FaithfullyFlat := by
  classical
  have hfin := minimalPrimes.finite_of_isNoetherianRing B
  obtain ⟨P, hP⟩ := (Ideal.nonempty_minimalPrimes (bot_ne_top (α := Ideal B)) : _)
  have hPp : P.IsPrime := hP.1.1
  -- an element outside of `P` which kills it
  have hsep : ∀ Q ∈ hfin.toFinset.erase P, ∃ a ∈ Q, a ∉ P := fun Q hQ => by
    obtain ⟨hne, hQ⟩ := Finset.mem_erase.1 hQ
    by_contra! h
    exact hne ((hP.2 (hfin.mem_toFinset.1 hQ).1 h).antisymm' h)
  choose a ha ha' using hsep
  let f₀ : B := ∏ Q ∈ (hfin.toFinset.erase P).attach, a Q.1 Q.2
  have hf₀ : f₀ ∉ P := fun h => by
    obtain ⟨Q, -, hQ⟩ := hPp.prod_mem_iff.1 h
    exact ha' _ _ hQ
  have hkill : ∀ x ∈ P, f₀ * x = 0 := fun x hx => by
    refine IsReduced.eq_zero _ ?_
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro Q hQ
    have : Q.IsPrime := hQ
    obtain ⟨Q', hQ', hle⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal B) ≤ Q)
    by_cases hQP : Q' = P
    · exact Q.mul_mem_left _ (hle (hQP ▸ hx))
    have hQ'' : Q' ∈ hfin.toFinset.erase P := Finset.mem_erase.2 ⟨hQP, hfin.mem_toFinset.2 hQ'⟩
    refine Q.mul_mem_right _ (hle (Ideal.mem_of_dvd _ ?_ (ha Q' hQ'')))
    exact Finset.dvd_prod_of_mem (fun Q : (hfin.toFinset.erase P : Finset _) => a Q.1 Q.2)
      (Finset.mem_attach _ ⟨Q', hQ''⟩)
  -- generic freeness over the component
  let I := P.map φ
  let _ : Algebra (B ⧸ P) (G ⧸ I) :=
    (Ideal.quotientMap I φ Ideal.le_comap_map).toAlgebra
  have : Algebra.FiniteType (B ⧸ P) (G ⧸ I) := by
    have h := (RingHom.FiniteType.of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective).comp hft
    exact RingHom.FiniteType.of_comp_finiteType (f := Ideal.Quotient.mk P)
      (g := algebraMap (B ⧸ P) (G ⧸ I)) (by
        rwa [RingHom.algebraMap_toAlgebra, Ideal.quotientMap_comp_mk])
  have : IsNoetherianRing (B ⧸ P) :=
    isNoetherianRing_of_surjective B _ (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  obtain ⟨g, hg, s, hs, hspan⟩ :=
    ClassicalLanglands.Flatness.exists_ne_zero_isFreeAway (B ⧸ P) (G ⧸ I) (G ⧸ I)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem] at hg
  let f := f₀ * g
  have hf : f ∉ P := fun h => (hPp.mem_or_mem h).elim hf₀ hg
  have hf0 : f ≠ 0 := fun h => hf (h ▸ P.zero_mem)
  refine ⟨f, hf0, ?_⟩
  let Bf := Localization.Away f
  let Gf := Localization.Away (φ f)
  let _ : Algebra Bf Gf := (Localization.awayMap φ f).toAlgebra
  suffices Module.FaithfullyFlat Bf Gf from this
  have hmap : ∀ b, algebraMap Bf Gf (algebraMap B Bf b) = algebraMap G Gf (φ b) := fun b =>
    IsLocalization.map_eq (T := Submonoid.powers (φ f)) (S := Bf) (Q := Gf) (g := φ)
      (by rintro _ ⟨n, rfl⟩; exact ⟨n, (map_pow φ f n).symm⟩) b
  have hPf : ∀ x ∈ P, algebraMap B Bf x = 0 := fun x hx =>
    (IsLocalization.map_eq_zero_iff (Submonoid.powers f) Bf x).2
      ⟨⟨f, Submonoid.mem_powers f⟩, by rw [mul_right_comm, hkill x hx, zero_mul]⟩
  have hIf : I ≤ RingHom.ker (algebraMap G Gf) := Ideal.map_le_iff_le_comap.2 fun x hx => by
    rw [Ideal.mem_comap, RingHom.mem_ker, ← hmap, hPf x hx, map_zero]
  let ψ : G ⧸ I →+* Gf := Ideal.Quotient.lift I (algebraMap G Gf) hIf
  have hsmul : ∀ (b : B) (y : G ⧸ I),
      ψ (Ideal.Quotient.mk P b • y) = algebraMap B Bf b • ψ y := fun b y => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hmap]
    rfl
  have hψ : ∀ y, ψ (Ideal.Quotient.mk I y) = algebraMap G Gf y := fun _ => rfl
  have hfu : IsUnit (algebraMap B Bf f) := IsLocalization.Away.algebraMap_isUnit f
  -- the free set stays independent and spans
  have hli : LinearIndependent Bf (fun x : s => ψ x) := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    obtain ⟨⟨d, hd⟩, hcd⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers f) t c
    choose b hb using hcd
    have hsum : ψ (∑ j ∈ t.attach, Ideal.Quotient.mk P (b j.1 j.2) • (j.1 : G ⧸ I)) = 0 := by
      simp only [map_sum, hsmul, hb, Algebra.smul_def d, mul_smul]
      rw [Finset.sum_attach t fun j => algebraMap B Bf d • c j • ψ (j : G ⧸ I),
        ← Finset.smul_sum, hc, smul_zero]
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
      (∑ j ∈ t.attach, Ideal.Quotient.mk P (b j.1 j.2) • (j.1 : G ⧸ I))
    rw [← hy, hψ,
      IsLocalization.map_eq_zero_iff (Submonoid.powers (φ f)) Gf] at hsum
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := hsum
    have h0 : ∑ j ∈ t.attach,
        Ideal.Quotient.mk P (f ^ N * b j.1 j.2) • (j.1 : G ⧸ I) = 0 := by
      simp only [map_mul, mul_smul, ← Finset.smul_sum, ← hy]
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk, map_pow,
        ← map_mul, hN, map_zero]
    have h1 := Ideal.Quotient.eq_zero_iff_mem.1
      (linearIndependent_iff'.1 (hs.linearIndependent.comp (fun j : t => (j.1 : s))
        Subtype.val_injective) _ _ h0 ⟨i, hi⟩ (Finset.mem_attach _ _))
    have h2 : b i hi ∈ P := (hPp.mem_or_mem h1).resolve_left fun h => hf (hPp.mem_of_pow_mem N h)
    have h3 := hb i hi
    rw [hPf _ h2, Algebra.smul_def] at h3
    obtain ⟨n, rfl⟩ := hd
    rw [map_pow] at h3
    exact (hfu.pow n).mul_right_eq_zero.1 h3.symm
  have hgen : ⊤ ≤ Submodule.span Bf (Set.range fun x : s => ψ x) := by
    intro z _
    obtain ⟨y, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (φ f)) z
    obtain ⟨N, hN⟩ := hspan (Ideal.Quotient.mk I y)
    have hmem : ψ (Ideal.Quotient.mk P g ^ N • Ideal.Quotient.mk I y) ∈
        Submodule.span Bf (Set.range fun x : s => ψ x) := by
      refine Submodule.span_induction (fun x hx => Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
        (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
        (fun c x _ hx => ?_) hN
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [hsmul]
      exact Submodule.smul_mem _ _ hx
    rw [← map_pow, hsmul, hψ] at hmem
    have hu : IsUnit (algebraMap B Bf (g ^ N)) := by
      rw [map_pow]
      exact (isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left g f₀)) hfu).pow N
    rw [Submodule.smul_mem_iff_of_isUnit _ hu] at hmem
    refine (Submodule.smul_mem_iff_of_isUnit _ (hfu.pow n)).1 ?_
    rw [Algebra.smul_def, ← map_pow, hmap, map_pow]
    exact (IsLocalization.mk'_spec' Gf y (⟨φ f ^ n, n, rfl⟩ : Submonoid.powers (φ f))).symm ▸ hmem
  have : Nonempty s := by
    by_contra! hempty
    obtain ⟨N, hN⟩ := hspan 1
    rw [Set.eq_empty_of_isEmpty s, Submodule.span_empty, Submodule.mem_bot,
      Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra, ← map_pow,
      Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hN
    have h := (IsLocalization.map_eq_zero_iff (Submonoid.powers (φ f)) Gf _).1 (hIf hN)
    obtain ⟨⟨_, M, rfl⟩, hM⟩ := h
    simp only [← map_pow, ← map_mul] at hM
    rw [← map_zero φ] at hM
    exact hf (hPp.mem_of_pow_mem M (((hPp.mem_or_mem (hinj hM ▸ P.zero_mem :
      f ^ M * g ^ N ∈ P))).resolve_right fun h => hg (hPp.mem_of_pow_mem N h)))
  exact .of_linearEquiv Bf _ (Module.Basis.mk hli hgen).repr

open TensorProduct in
/-- If a composite is flat and its second map is faithfully flat then its first map is flat. -/
theorem Flat.of_comp_faithfullyFlat {X : Type u} [CommRing X] {φ : B →+* G} {ψ : G →+* X}
    (h : (ψ.comp φ).Flat) (hψ : ψ.FaithfullyFlat) : φ.Flat := by
  algebraize [φ, ψ, ψ.comp φ]
  change Module.Flat B G
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ i hi
  let iG : G ⊗[B] N →ₗ[G] G ⊗[B] N' := AlgebraTensorModule.map LinearMap.id i
  suffices Function.Injective iG from this
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective G X]
  have key : (AlgebraTensorModule.cancelBaseChange B G G X N').toLinearMap ∘ₗ iG.lTensor X =
      (AlgebraTensorModule.map (A := G) LinearMap.id i) ∘ₗ
        (AlgebraTensorModule.cancelBaseChange B G G X N).toLinearMap := by
    ext x n
    simp [iG]
  refine Function.Injective.of_comp
    (f := AlgebraTensorModule.cancelBaseChange B G G X N') ?_
  have hkey : ⇑(AlgebraTensorModule.cancelBaseChange B G G X N') ∘ iG.lTensor X =
      i.lTensor X ∘ AlgebraTensorModule.cancelBaseChange B G G X N := funext fun x =>
    LinearMap.congr_fun key x
  rw [hkey]
  exact (Module.Flat.lTensor_preserves_injective_linearMap i hi).comp (LinearEquiv.injective _)

end RingHom

namespace CommRingCat

variable {B A G X : CommRingCat.{u}} {φ : B ⟶ G} {α β : B ⟶ A} {γα γβ : G ⟶ X} {m : A ⟶ X}

/-- A map faithfully flat over a basic open set is faithfully flat if its base changes along two
maps agree, and the translate of the open set by the first meets every fibre of the second. -/
theorem faithfullyFlat_of_isPushout_of_awayMap (hα : IsPushout φ α γα m)
    (hβ : IsPushout φ β γβ m) (hflat : β.hom.Flat) {f : B}
    (hf : (Localization.awayMap φ.hom f).FaithfullyFlat)
    (hmeet : ∀ p : PrimeSpectrum B, ∃ q : PrimeSpectrum A,
      PrimeSpectrum.comap β.hom q = p ∧ α f ∉ q.asIdeal) :
    φ.hom.FaithfullyFlat := by
  let R := CommRingCat.of (Localization.Away (α f))
  let ι : A ⟶ R := CommRingCat.ofHom (algebraMap A (Localization.Away (α f)))
  have hι : ι.hom.Flat :=
    RingHom.flat_algebraMap_iff.2 (IsLocalization.flat (Localization.Away (α f))
      (Submonoid.powers (α f)))
  have stable : (RingHom.toMorphismProperty fun {R S} [CommRing R] [CommRing S] (f : R →+* S) =>
      f.FaithfullyFlat).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
      RingHom.FaithfullyFlat.isStableUnderBaseChange
  have sqα := hα.paste_vert (IsPushout.of_hasPushout m ι)
  have sqβ := hβ.paste_vert (IsPushout.of_hasPushout m ι)
  -- the base change along the translated open set
  let Bf := Localization.Away f
  let φf : CommRingCat.of Bf ⟶ CommRingCat.of (Localization.Away (φ f)) :=
    CommRingCat.ofHom (Localization.awayMap φ.hom f)
  let g : B →+* Localization.Away (α f) :=
    (algebraMap A (Localization.Away (α f))).comp α.hom
  have hu : IsUnit (g f) := IsLocalization.Away.algebraMap_isUnit (α f)
  let α' : CommRingCat.of Bf ⟶ R :=
    CommRingCat.ofHom (IsLocalization.Away.lift (S := Bf) f hu)
  have hα' : α ≫ ι = CommRingCat.ofHom (algebraMap B Bf) ≫ α' :=
    CommRingCat.hom_ext (IsLocalization.Away.lift_comp (S := Bf) f hu).symm
  have : IsLocalization ((Submonoid.powers f).map φ.hom) (Localization.Away (φ f)) := by
    rw [Submonoid.map_powers]
    infer_instance
  have loc : IsPushout φ (CommRingCat.ofHom (algebraMap B Bf))
      (CommRingCat.ofHom (algebraMap G (Localization.Away (φ f)))) φf :=
    CommRingCat.isPushout_of_isLocalization φ.hom (Localization.awayMap φ.hom f)
      (IsLocalization.map_comp _) (Submonoid.powers f)
  rw [hα'] at sqα
  have hn : (pushout.inr m ι).hom.FaithfullyFlat :=
    MorphismProperty.IsStableUnderCobaseChange.of_isPushout (self := stable)
      (sqα.of_top' loc).flip hf
  -- the second base change is faithfully flat
  have hιβ : (β ≫ ι).hom.FaithfullyFlat := by
    rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    refine ⟨RingHom.Flat.comp hflat hι, fun p => ?_⟩
    obtain ⟨q, hq, hqf⟩ := hmeet p
    have : q ∈ Set.range (PrimeSpectrum.comap ι.hom) := by
      rw [show Set.range (PrimeSpectrum.comap ι.hom) = (PrimeSpectrum.basicOpen (α f) : Set _) from
        PrimeSpectrum.localization_away_comap_range (Localization.Away (α f)) (α f)]
      exact hqf
    obtain ⟨r, hr⟩ := this
    exact ⟨r, by rw [CommRingCat.hom_comp, PrimeSpectrum.comap_comp_apply, hr, hq]⟩
  have hG : (γβ ≫ pushout.inl m ι).hom.FaithfullyFlat :=
    MorphismProperty.IsStableUnderCobaseChange.of_isPushout (self := stable) sqβ hιβ
  have hcomp : (φ ≫ γβ ≫ pushout.inl m ι).hom.FaithfullyFlat := by
    rw [sqβ.w]
    exact RingHom.FaithfullyFlat.stableUnderComposition _ _ hιβ hn
  obtain ⟨hcflat, hcsurj⟩ := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hcomp
  refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2 ⟨?_, fun p => ?_⟩
  · exact RingHom.Flat.of_comp_faithfullyFlat hcflat hG
  · obtain ⟨q, hq⟩ := hcsurj p
    exact ⟨PrimeSpectrum.comap (γβ ≫ pushout.inl m ι).hom q, by
      rw [← PrimeSpectrum.comap_comp_apply, ← CommRingCat.hom_comp, hq]⟩

end CommRingCat
