/-
Local frames and descent of submodules of free modules.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.CoordMap
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Support

/-!
# Local frames and descent

A submodule of `A^ι` with finitely generated projective quotient of constant rank is framed near
every prime; it is determined by its images in the localisations of a cover, and framed
submodules of these localisations glue.
-/

open Matrix TensorProduct

universe u

namespace Module

variable {A : Type*} [CommRing A] {P Q : Type*} [AddCommGroup P] [Module A P] [AddCommGroup Q]
  [Module A Q]

/-- A surjection between projective modules of the same rank is injective. -/
theorem injective_of_surjective_of_rankAtStalk_eq [Module.Finite A P] [Module.Projective A P]
    [Module.Finite A Q] [Module.Projective A Q] (f : P →ₗ[A] Q) (hf : Function.Surjective f)
    (h : ∀ p : PrimeSpectrum A, rankAtStalk P p = rankAtStalk Q p) : Function.Injective f := by
  obtain ⟨g, hg⟩ := projective_lifting_property f LinearMap.id hf
  have hfg (x : Q) : f (g x) = x := LinearMap.congr_fun hg x
  let π : P →ₗ[A] LinearMap.ker f := LinearMap.codRestrict _ (LinearMap.id - g ∘ₗ f)
    fun x => by simp [hfg]
  have hπ (k : LinearMap.ker f) : π k = k := by
    ext
    simp [π, LinearMap.mem_ker.1 k.2]
  have : Module.Projective A (LinearMap.ker f) :=
    Module.Projective.of_split (LinearMap.ker f).subtype π (LinearMap.ext hπ)
  have : Module.Finite A (LinearMap.ker f) :=
    Module.Finite.of_surjective π fun k => ⟨k, hπ k⟩
  let e : P ≃ₗ[A] Q × LinearMap.ker f :=
    LinearEquiv.ofLinearMap (f.prod π) (g.coprod (LinearMap.ker f).subtype)
      (by
        ext x <;> simp [π, hfg, LinearMap.prod_apply])
      (by
        ext x
        simp [π])
  have h0 : rankAtStalk (R := A) (LinearMap.ker f) = 0 := by
    ext p
    have := congrFun (rankAtStalk_eq_of_equiv e) p
    rw [rankAtStalk_prod, Pi.add_apply, h p] at this
    simpa using this.symm
  have := rankAtStalk_eq_zero_iff_subsingleton.1 h0
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.eq_bot_of_subsingleton

end Module

namespace Submodule

variable {A : Type u} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Near every prime some coordinate vectors span the quotient by a submodule, as many of them as
its rank there. -/
theorem exists_smul_single_mem (L : Submodule A (ι → A)) [Module.Finite A ((ι → A) ⧸ L)]
    [Module.Projective A ((ι → A) ⧸ L)] (q : PrimeSpectrum A) :
    ∃ (T : Finset ι) (g : A), g ∉ q.asIdeal ∧
      T.card = Module.rankAtStalk ((ι → A) ⧸ L) q ∧
      ∀ c, g • (Pi.single c 1 : ι → A) ∈
        L ⊔ span A ((fun b => (Pi.single b 1 : ι → A)) '' (T : Set ι)) := by
  classical
  let Q := (ι → A) ⧸ L
  let k := q.asIdeal.ResidueField
  let v : ι → k ⊗[A] Q := fun c => (1 : k) ⊗ₜ[A] L.mkQ (Pi.single c 1)
  have hspanQ : span A (Set.range fun c => L.mkQ (Pi.single c 1)) = ⊤ := by
    have : (fun c => L.mkQ (Pi.single c 1)) = L.mkQ ∘ (Pi.basisFun A ι) :=
      funext fun c => by simp
    rw [this, Set.range_comp, span_image, (Pi.basisFun A ι).span_eq, map_top, range_mkQ]
  have hspanv : span k (Set.range v) = ⊤ := by
    have := congrArg (Submodule.baseChange k) hspanQ
    rw [baseChange_top, baseChange_span, ← Set.range_comp] at this
    exact this
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' k v
  rw [hspanv] at hsp
  have := Fintype.ofInjective a ha
  let bas : Module.Basis κ k (k ⊗[A] Q) := .mk hli hsp.ge
  have hcard : Fintype.card κ = Module.rankAtStalk Q q := by
    rw [← Module.finrank_eq_card_basis bas, Module.rankAtStalk_eq]
  let T : Finset ι := Finset.univ.image a
  let W : Submodule A Q := span A (Set.range fun b : κ => L.mkQ (Pi.single (a b) 1))
  have hW : q ∉ Module.support A (Q ⧸ W) := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ :=
      (LinearMap.baseChange_surjective k (W.mkQ_surjective) : Function.Surjective
        (W.mkQ.baseChange k)) x
    rw [← bas.sum_repr y, map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    have h0 : W.mkQ (L.mkQ (Pi.single (a b) 1)) = 0 :=
      (Quotient.mk_eq_zero W).2 (subset_span ⟨b, rfl⟩)
    rw [map_smul, Module.Basis.mk_apply, Function.comp_apply, LinearMap.baseChange_tmul, h0,
      tmul_zero, smul_zero]
  rw [Module.mem_support_iff_of_finite] at hW
  obtain ⟨g, hg, hgq⟩ := SetLike.not_le_iff_exists.1 hW
  refine ⟨T, g, hgq, by rw [Finset.card_image_of_injective _ ha, Finset.card_univ, hcard],
    fun c => ?_⟩
  have h1 : g • L.mkQ (Pi.single c 1) ∈ W := by
    rw [← Quotient.mk_eq_zero, Quotient.mk_smul]
    exact Module.mem_annihilator.1 hg _
  rw [← map_smul] at h1
  have h2 : W ≤ map L.mkQ (span A ((fun b => (Pi.single b 1 : ι → A)) '' (T : Set ι))) := by
    refine span_le.2 ?_
    rintro _ ⟨b, rfl⟩
    exact mem_map_of_mem (subset_span ⟨a b, by simp [T], rfl⟩)
  have h3 := mem_comap.2 (h2 h1)
  rwa [comap_map_mkQ] at h3

/-- A submodule whose quotient is projective of constant rank is framed near every prime. -/
theorem exists_isFramed_coordMap (L : Submodule A (ι → A)) [Module.Finite A ((ι → A) ⧸ L)]
    [Module.Projective A ((ι → A) ⧸ L)] {i : ℕ}
    (hr : ∀ p, Module.rankAtStalk (R := A) ((ι → A) ⧸ L) p + i = Fintype.card ι)
    (q : PrimeSpectrum A) :
    ∃ g ∉ q.asIdeal, ∃ s : Fin i → ι,
      (coordMap (algebraMap A (Localization.Away g)) L).IsFramed s := by
  classical
  obtain ⟨T, g, hgq, hTcard, hgen⟩ := exists_smul_single_mem L q
  refine ⟨g, hgq, ?_⟩
  let B := Localization.Away g
  let f := algebraMap A B
  let L' := coordMap f L
  have : Module.Finite B ((ι → B) ⧸ L') := finite_quotient_coordMap L
  have : Module.Projective B ((ι → B) ⧸ L') := projective_quotient_coordMap L
  let E : (↥T → B) →ₗ[B] (ι → B) := Fintype.linearCombination B fun b => Pi.single b.1 1
  have hE (w : ↥T → B) (c : ι) :
      E w c = if h : c ∈ T then w ⟨c, h⟩ else 0 := by
    simp only [E, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨c, h⟩ (fun b _ hb => if_neg fun hc => hb (Subtype.ext hc.symm))
        (by simp), if_pos rfl]
    · exact Finset.sum_eq_zero fun b _ => if_neg fun (hc : c = b.1) => h (hc ▸ b.2)
  let φ := L'.mkQ ∘ₗ E
  have hunit : IsUnit (f g) := IsLocalization.Away.algebraMap_isUnit g
  have hφs : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have hgenB (c : ι) : L'.mkQ (Pi.single c 1) ∈ LinearMap.range φ := by
      obtain ⟨l, hl, x, hx, hlx⟩ := mem_sup.1 (hgen c)
      have hx' : L'.mkQ (f ∘ x) ∈ LinearMap.range φ := by
        clear hlx
        induction hx using span_induction with
        | mem y hy =>
          obtain ⟨b, hb, rfl⟩ := hy
          refine ⟨Pi.single ⟨b, hb⟩ 1, congrArg L'.mkQ ?_⟩
          funext d
          rw [hE, Function.comp_apply]
          simp only [Pi.single_apply, Subtype.mk.injEq]
          split_ifs <;> simp_all
        | zero =>
          rw [show (f ∘ (0 : ι → A)) = 0 from funext fun _ => map_zero f, map_zero]
          exact zero_mem _
        | add y z _ _ hy hz => rw [comp_add, map_add]; exact add_mem hy hz
        | smul r y _ hy => rw [comp_smul, map_smul]; exact smul_mem _ _ hy
      have h1 : f ∘ (g • (Pi.single c 1 : ι → A)) = f g • (Pi.single c 1 : ι → B) := by
        funext d
        simp [Pi.single_apply, apply_ite f]
      have h2 : f g • L'.mkQ (Pi.single c 1) ∈ LinearMap.range φ := by
        rw [← map_smul, ← h1, ← hlx, comp_add, map_add, mkQ_apply L',
          (Quotient.mk_eq_zero L').2 (comp_mem_coordMap hl), zero_add]
        exact hx'
      obtain ⟨u, hu⟩ := hunit.exists_left_inv
      simpa [smul_smul, hu] using smul_mem _ u h2
    rw [← map_top L'.mkQ |>.trans L'.range_mkQ, ← (Pi.basisFun B ι).span_eq, map_span, span_le]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    rw [Pi.basisFun_apply]
    exact hgenB c
  have hrank (p : PrimeSpectrum B) :
      Module.rankAtStalk ((ι → B) ⧸ L') p + i = Fintype.card ι := by
    rw [rankAtStalk_quotient_coordMap]
    exact hr _
  have hTi : T.card + i = Fintype.card ι := by rw [hTcard, hr q]
  have hφi : Function.Injective φ := by
    refine Module.injective_of_surjective_of_rankAtStalk_eq φ hφs fun p => ?_
    have : Nontrivial B := ⟨⟨0, 1, fun he => p.2.ne_top <| by
      rw [Ideal.eq_top_iff_one, ← he]; exact zero_mem _⟩⟩
    have := hrank p
    rw [Module.rankAtStalk_eq_finrank_of_free]
    simp only [Pi.natCast_apply, Nat.cast_id, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe]
    omega
  have hcompl : Fintype.card {c // c ∉ T} = i := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  let e : Fin i ≃ {c // c ∉ T} := (Fintype.equivFinOfCardEq hcompl).symm
  choose w hw using fun a : Fin i => hφs (L'.mkQ (Pi.single (e a).1 1))
  let M : Matrix ι (Fin i) B := Matrix.of fun c a =>
    (Pi.single (e a).1 (1 : B) : ι → B) c - E (w a) c
  have hcol (a : Fin i) : (fun c => M c a) ∈ L' := (Quotient.eq L').1 (hw a).symm
  refine ⟨fun a => (e a).1, M, ?_, le_antisymm ?_ ?_⟩
  · ext a b
    simp only [submatrix_apply, id_eq, M, Matrix.of_apply]
    rw [hE, dif_neg (e a).2, sub_zero, one_apply, Pi.single_apply]
    simp [Subtype.coe_inj]
  · intro v hv
    refine ⟨fun a => v (e a).1, ?_⟩
    let r := v - M *ᵥ fun a => v (e a).1
    have hmem : M *ᵥ (fun a => v (e a).1) ∈ L' := by
      have : M *ᵥ (fun a => v (e a).1) = ∑ a, v (e a).1 • fun c => M c a := by
        funext c
        simp [mulVec, dotProduct, mul_comm]
      rw [this]
      exact sum_mem fun a _ => smul_mem _ _ (hcol a)
    have hr0 (c : ι) (hc : c ∉ T) : r c = 0 := by
      obtain ⟨a, ha⟩ := e.surjective ⟨c, hc⟩
      obtain rfl : (e a).1 = c := congrArg Subtype.val ha
      simp only [r, Pi.sub_apply, mulVec, dotProduct, M, Matrix.of_apply, hE, dif_neg (e a).2,
        sub_zero, Pi.single_apply, Subtype.coe_inj, e.injective.eq_iff]
      simp
    have hrE : E (fun b => r b.1) = r := by
      funext c
      rw [hE]
      split_ifs with h
      · rfl
      · exact (hr0 c h).symm
    have : φ (fun b => r b.1) = φ 0 := by
      rw [map_zero, LinearMap.comp_apply, hrE, mkQ_apply, Quotient.mk_eq_zero]
      exact sub_mem hv hmem
    have hz := hrE.symm.trans ((congrArg E (hφi this)).trans (map_zero E))
    exact (sub_eq_zero.1 hz).symm
  · rintro _ ⟨x, rfl⟩
    have : M.mulVecLin x = ∑ a, x a • fun c => M c a := by
      funext c
      simp [mulVec, dotProduct, mul_comm]
    rw [this]
    exact sum_mem fun a _ => smul_mem _ _ (hcol a)

section Cover

variable {σ : Type*} (g : σ → A) (B : σ → Type u) [∀ j, CommRing (B j)] [∀ j, Algebra A (B j)]
  [∀ j, IsLocalization.Away (g j) (B j)]

omit [DecidableEq ι] in
include g in
/-- Membership in a submodule is local. -/
theorem mem_of_forall_comp_mem (hg : Ideal.span (Set.range g) = ⊤) {L : Submodule A (ι → A)}
    {v : ι → A} (h : ∀ j, algebraMap A (B j) ∘ v ∈ coordMap (algebraMap A (B j)) L) : v ∈ L := by
  refine mem_of_span_eq_top_of_smul_pow_mem _ (Set.range g) hg v ?_
  rintro ⟨_, j, rfl⟩
  exact exists_smul_mem_of_comp_mem (g := g j) (h j)

omit [DecidableEq ι] in
include g in
/-- A submodule is determined by its images in the localisations of a cover. -/
theorem eq_of_forall_coordMap_eq (hg : Ideal.span (Set.range g) = ⊤)
    {L L' : Submodule A (ι → A)}
    (h : ∀ j, coordMap (algebraMap A (B j)) L = coordMap (algebraMap A (B j)) L') : L = L' := by
  apply le_antisymm <;> intro v hv <;> refine mem_of_forall_comp_mem g B hg fun j => ?_
  · exact h j ▸ comp_mem_coordMap hv
  · exact (h j).symm ▸ comp_mem_coordMap hv

variable [Fintype σ]

omit [DecidableEq ι] in
include g in
/-- Submodules of the localisations which agree on the overlaps come from one submodule. -/
theorem exists_coordMap_eq (Lj : ∀ j, Submodule (B j) (ι → B j))
    (h : ∀ (j k : σ) (C : Type u) [CommRing C] [Algebra A C] (φ : B j →ₐ[A] C) (ψ : B k →ₐ[A] C),
      coordMap φ.toRingHom (Lj j) = coordMap ψ.toRingHom (Lj k)) :
    ∃ L : Submodule A (ι → A), ∀ j, coordMap (algebraMap A (B j)) L = Lj j := by
  classical
  refine ⟨⨅ j, ((Lj j).restrictScalars A).comap ((Algebra.linearMap A (B j)).compLeft ι),
    fun j => le_antisymm ?_ fun w hw => ?_⟩
  · rw [coordMap, span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact mem_iInf _ |>.1 hv j
  · -- clear the denominators of `w`
    have hw' : w ∈ coordMap (algebraMap A (B j)) (⊤ : Submodule A (ι → A)) := by
      rw [← (Pi.basisFun (B j) ι).sum_repr w]
      refine sum_mem fun c _ => smul_mem _ _ ?_
      rw [Pi.basisFun_apply]
      convert comp_mem_coordMap (mem_top (x := (Pi.single c 1 : ι → A))) using 1
      funext d
      simp [Pi.single_apply, apply_ite (algebraMap A (B j))]
    obtain ⟨k, v, -, hv⟩ := exists_of_mem_coordMap (g := g j) hw'
    have hn (l : σ) : ∃ n, algebraMap A (B l) ∘ (g j ^ n • v) ∈ Lj l := by
      let C := Localization.Away (algebraMap A (B l) (g j))
      let ψ : B l →ₐ[A] C := IsScalarTower.toAlgHom A (B l) C
      have hu : IsUnit (algebraMap A C (g j)) := by
        rw [IsScalarTower.algebraMap_apply A (B l) C]
        exact IsLocalization.Away.algebraMap_isUnit _
      let φ : B j →ₐ[A] C := IsLocalization.liftAlgHom (M := Submonoid.powers (g j))
        (f := Algebra.ofId A C) (fun y => by
          obtain ⟨m, hm⟩ := y.2
          simpa [← hm, map_pow] using hu.pow m)
      have hC : φ.toRingHom ∘ (algebraMap A (B j) ∘ v) ∈ coordMap φ.toRingHom (Lj j) := by
        refine comp_mem_coordMap ?_
        rw [← hv, ← algebraMap_smul (B j)]
        exact smul_mem _ _ hw
      rw [h j l C φ ψ] at hC
      have hC' : algebraMap (B l) C ∘ (algebraMap A (B l) ∘ v) ∈
          coordMap (algebraMap (B l) C) (Lj l) := by
        have hc : algebraMap (B l) C ∘ (algebraMap A (B l) ∘ v) =
            φ.toRingHom ∘ (algebraMap A (B j) ∘ v) := funext fun c =>
          ((φ.commutes (v c)).trans (IsScalarTower.algebraMap_apply A (B l) C (v c))).symm
        rw [hc]
        exact hC
      obtain ⟨n, hn⟩ := exists_smul_mem_of_comp_mem (g := algebraMap A (B l) (g j)) hC'
      exact ⟨n, by rwa [comp_smul, map_pow]⟩
    choose n hn using hn
    obtain ⟨u, hu⟩ :=
      ((IsLocalization.Away.algebraMap_isUnit (g j) (S := B j)).pow
        (Finset.univ.sum n + k)).exists_left_inv
    have hmem : algebraMap A (B j) ∘ (g j ^ Finset.univ.sum n • v) ∈
        coordMap (algebraMap A (B j))
          (⨅ j, ((Lj j).restrictScalars A).comap ((Algebra.linearMap A (B j)).compLeft ι)) := by
      refine comp_mem_coordMap ((mem_iInf _).2 fun l => ?_)
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le
        (Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ l))
      change algebraMap A (B l) ∘ (g j ^ Finset.univ.sum n • v) ∈ Lj l
      rw [he, add_comm, pow_add, mul_smul, comp_smul]
      exact smul_mem _ _ (hn l)
    have := smul_mem _ u hmem
    rw [comp_smul, ← hv, ← algebraMap_smul (B j) (g j ^ k), smul_smul, smul_smul] at this
    rwa [show u * algebraMap A (B j) (g j ^ Finset.univ.sum n) * algebraMap A (B j) (g j ^ k) = 1
      by rw [mul_assoc, ← map_mul, ← pow_add, map_pow, hu], one_smul] at this

omit [DecidableEq ι] in
include g in
/-- A submodule which is framed on a cover has projective quotient. -/
theorem projective_quotient_of_forall_isFramed (hg : Ideal.span (Set.range g) = ⊤)
    (L : Submodule A (ι → A)) {i : ℕ}
    (hL : ∀ j, ∃ s : Fin i → ι, (coordMap (algebraMap A (B j)) L).IsFramed s) :
    Module.Projective A ((ι → A) ⧸ L) := by
  classical
  choose s M hM using hL
  choose k l hl hkl using fun j a =>
    exists_of_mem_coordMap (g := g j) ((hM j).col_mem a)
  let K : σ → ℕ := fun j => Finset.univ.sum (k j)
  let R₀ : σ → (ι → A) →ₗ[A] (ι → A) := fun j =>
    ∑ a, (LinearMap.proj (s j a)).smulRight (g j ^ (K j - k j a) • l j a)
  have hR₀ (j : σ) (v : ι → A) : algebraMap A (B j) ∘ R₀ j v =
      algebraMap A (B j) (g j ^ K j) • (M j *ᵥ ((algebraMap A (B j) ∘ v) ∘ s j)) := by
    funext c
    simp only [R₀, Function.comp_apply, LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : algebraMap A (B j) (l j a c) = algebraMap A (B j) (g j ^ k j a) * M j c a := by
      rw [← Algebra.smul_def]
      exact (congrFun (hkl j a) c).symm
    have h2 : k j a ≤ K j := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [h1, show g j ^ K j = g j ^ (K j - k j a) * g j ^ k j a by
      rw [← pow_add, Nat.sub_add_cancel h2], map_mul]
    ring
  have hm (j : σ) (v : ι → A) : R₀ j v ∈ L := by
    simp only [R₀, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    exact sum_mem fun a _ => smul_mem _ _ (smul_mem _ _ (hl j a))
  -- the error on the finitely many generators is killed by a further power
  have hfg : L.FG := by
    refine ⟨Finset.univ.image fun p : σ × Fin i => l p.1 p.2, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine le_antisymm (span_le.2 ?_) fun v hv => ?_
    · rintro _ ⟨p, rfl⟩
      exact hl p.1 p.2
    · refine mem_of_forall_comp_mem g B hg fun j => ?_
      rw [← (hM j).mem_iff.1 (comp_mem_coordMap hv)]
      have : ∀ a, (fun c => M j c a) ∈ coordMap (algebraMap A (B j))
          (span A (Set.range fun p : σ × Fin i => l p.1 p.2)) := by
        intro a
        obtain ⟨u, hu⟩ :=
          ((IsLocalization.Away.algebraMap_isUnit (g j) (S := B j)).pow (k j a)).exists_left_inv
        have h1 := smul_mem _ u (comp_mem_coordMap (f := algebraMap A (B j))
          (subset_span ⟨(j, a), rfl⟩ : l j a ∈ span A (Set.range fun p : σ × Fin i => l p.1 p.2)))
        rwa [← hkl, ← algebraMap_smul (B j) (g j ^ k j a), smul_smul, map_pow, hu, one_smul] at h1
      have hsum : ∀ x : Fin i → B j, M j *ᵥ x = ∑ a, x a • fun c => M j c a := fun x => by
        funext c
        simp [mulVec, dotProduct, mul_comm]
      rw [hsum]
      exact sum_mem fun a _ => smul_mem _ _ (this a)
  obtain ⟨S, hS⟩ := hfg
  have hkill (j : σ) : ∃ m : ℕ, ∀ v ∈ L, g j ^ m • R₀ j v = g j ^ (m + K j) • v := by
    have hv (v : ι → A) (hv : v ∈ S) (c : ι) :
        ∃ m : ℕ, g j ^ m * R₀ j v c = g j ^ m * (g j ^ K j * v c) := by
      refine IsLocalization.Away.exists_of_eq (S := B j) (g j) ?_
      have hvL : v ∈ L := hS ▸ subset_span hv
      have := congrFun (hR₀ j v) c
      rw [(hM j).mem_iff.1 (comp_mem_coordMap hvL)] at this
      rw [map_mul]
      exact this
    choose m hm' using hv
    refine ⟨S.attach.sum fun v => Finset.univ.sum (m v.1 v.2), fun v hv => ?_⟩
    rw [← hS] at hv
    induction hv using span_induction with
    | mem x hx =>
      funext c
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (le_trans
        (Finset.single_le_sum (fun i _ => Nat.zero_le (m x hx i)) (Finset.mem_univ c))
        (Finset.single_le_sum (f := fun v : {v // v ∈ S} => Finset.univ.sum (m v.1 v.2))
          (fun v _ => Nat.zero_le _) (Finset.mem_attach S ⟨x, hx⟩)))
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [he]
      simp only [pow_add]
      linear_combination (g j ^ e) * hm' x hx c
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, smul_add, hx, hy, smul_add]
    | smul r x _ hx => rw [map_smul, smul_comm, hx, smul_comm]
  choose m hm' using hkill
  have hspan : Ideal.span (Set.range fun j => g j ^ (m j + K j)) = ⊤ := by
    refine Ideal.eq_top_iff_one _ |>.2 ?_
    by_contra h
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 h)
    refine hP.ne_top (top_le_iff.1 ?_)
    rw [← hg]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact hP.isPrime.mem_of_pow_mem _ (hle (Ideal.subset_span ⟨j, rfl⟩))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.eq_top_iff_one _ |>.1 hspan)
  let r : (ι → A) →ₗ[A] (ι → A) := ∑ j, (c j * g j ^ m j) • R₀ j
  have hrL (v : ι → A) : r v ∈ L := by
    simp only [r, LinearMap.sum_apply, LinearMap.smul_apply]
    exact sum_mem fun j _ => smul_mem _ _ (hm j v)
  have hrid (v : ι → A) (hv : v ∈ L) : r v = v := by
    simp only [r, LinearMap.sum_apply, LinearMap.smul_apply]
    simp only [mul_smul, hm' _ v hv]
    simp only [smul_smul, ← Finset.sum_smul, hc, one_smul]
  refine Module.Projective.of_split
    (L.liftQ (LinearMap.id - r) fun v hv => by simp [hrid v hv]) L.mkQ ?_
  refine linearMap_qext _ (LinearMap.ext fun v => ?_)
  simp [(Quotient.mk_eq_zero L).2 (hrL v)]

end Cover

end Submodule
