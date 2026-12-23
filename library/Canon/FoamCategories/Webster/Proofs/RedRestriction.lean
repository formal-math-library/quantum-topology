/-
Restriction along an added red strand keeps projective modules projective.
-/
import Canon.Bridge.Proofs.Stendhal.AddStrand
import Canon.Lemmas.GradedModule.RestrictProjective
import Canon.Lemmas.KLR.RedStrandHom
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.LastStrandCases

/-!
# Restriction along an added red strand keeps projective modules projective

Let `e` be the sum of the idempotents of the triples whose last strand is red. An element of the
module `e T^λ` over `T^{λ⁻}` has finitely many coordinates, one for each triple and each cycle
word taking a red strand of the triple to the right end, so the module is a direct summand of a
finite free module.

## Main statements

* `KLR.TensorProductAlgebra.otherEquiv_redStrandHom`: the homomorphism that adds a red strand is
  the same map in the two parts of the library.
* `KLR.TensorProductAlgebra.isFGProjective_restrict_regular_red`: the restriction of the regular
  module is finitely generated and projective.
* `KLR.TensorProductAlgebra.isFGProjective_redStrandFunctors_snd_obj`: the restriction functor
  keeps finitely generated projective modules.
-/

noncomputable section

universe u v

/-- Restriction of the regular module along a map of algebras is finitely generated and projective
if the corner it cuts out has finitely many coordinates. -/
theorem GradedModuleCatB.isFGProjective_restrict_regular_of_coords {A B : Type u} [Ring A]
    [Ring B] {σ τ : Type*} [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B]
    [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜] {ℬ : ℤ → τ} [GradedRing ℬ]
    (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n) {ι : Type*} [Fintype ι] (b : ι → B)
    (c : B →+ ι → A) (hlin : ∀ a y, c (φ a * y) = a • c y)
    (hsum : ∀ y, φ 1 * y = y → ∑ j, φ (c y j) * b j = y) :
    isFGProjective 𝒜 ((restrict φ hφ).obj (regular ℬ)) := by
  let p : (ι → A) →ₗ[A] (restrict φ hφ).obj (regular ℬ) :=
    { toFun := fun v => (⟨∑ j, φ (v j) * b j, by
          show φ 1 * ∑ j, φ (v j) * b j = _
          simp [Finset.mul_sum, ← mul_assoc, ← map_mul]
          rfl⟩ : restrictCarrier φ (regular ℬ))
      map_add' := fun v w => Subtype.ext (by
        show ∑ j, φ (v j + w j) * b j = ∑ j, φ (v j) * b j + ∑ j, φ (w j) * b j
        simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun a v => Subtype.ext (by
        show ∑ j, φ ((a • v) j) * b j = φ a * ∑ j, φ (v j) * b j
        simp [Finset.mul_sum, mul_assoc]) }
  let s : (restrict φ hφ).obj (regular ℬ) →ₗ[A] ι → A :=
    { toFun := fun y => c (Subtype.val y)
      map_add' := fun y z => c.map_add _ _
      map_smul' := fun a y => hlin a _ }
  have h : p ∘ₗ s = LinearMap.id := LinearMap.ext fun y => Subtype.ext (hsum _ y.2)
  exact ⟨Module.Finite.of_surjective p fun y => ⟨s y, LinearMap.congr_fun h y⟩,
    Module.Projective.of_split s p h⟩

namespace Canon.Stendhal.AddsLastStrand

open scoped Classical
open StendhalAlgebra (e x tau)
open IsCrossingFamily (cycleProd)
open TensorProductAlgebra (ofStendhal)

variable {I : Type u} {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ}
  {π : Placement lam Λ ν N} {k : Type v} [Field k] {D : CartanDatum I}

/-- A red last strand gives finitely many coordinates on the diagrams that end in it. -/
theorem exists_coords (P : KLRParameters D k) (h : AddsLastStrand π none) :
    ∃ (b : ((z : Triple N L) × h.lengths z) → TensorProductAlgebra P Λ N)
      (c : TensorProductAlgebra P Λ N →+
        ((z : Triple N L) × h.lengths z) → TensorProductAlgebra P lam ν),
      (∀ a y, c (π.quotientHom P h.isViolated_place a * y) = a • c y) ∧
        ∀ y, π.quotientHom P h.isViolated_place 1 * y = y →
          ∑ j, π.quotientHom P h.isViolated_place (c y j) * b j = y := by
  have hbot : ∀ z, h.relations P z = ⊥ := fun z =>
    Submodule.span_eq_bot.2 fun G hG => absurd rfl hG.1
  choose lift hlift using TensorProductAlgebra.ofStendhal_surjective P Λ (ν := N)
  have hwd : ∀ r z, h.coord P z (lift (ofStendhal P Λ N r)) = h.coord P z r := fun r z => by
    have := h.coord_mem_relations z (r := lift (ofStendhal P Λ N r) - r)
      (by rw [map_sub, hlift, sub_self])
    rwa [hbot, Submodule.mem_bot, map_sub, sub_eq_zero] at this
  refine ⟨fun j => ofStendhal P Λ N
      (cycleProd (tau P Λ N) (KLR.size ν + m) j.2 * e P Λ j.1),
    AddMonoidHom.mk' (fun y j => h.coord P j.1 (lift y) 0 j.2) (fun y y' => funext fun j => ?_),
    fun a y => funext fun j => ?_, fun y hy => ?_⟩
  · conv_lhs => rw [← hlift y, ← hlift y', ← map_add, hwd, map_add]
    rfl
  · show h.coord P j.1 (lift _) 0 j.2 = a * h.coord P j.1 (lift y) 0 j.2
    obtain ⟨r, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P lam a
    conv_lhs => rw [← hlift y, π.quotientHom_ofStendhal P, ← map_mul, hwd, h.coord_hom_mul]
    simp [scale]
  · rw [Fintype.sum_sigma]
    have hz : ∀ z, ∑ d : h.lengths z, π.quotientHom P h.isViolated_place
        (h.coord P z (lift y) 0 d) *
          ofStendhal P Λ N (cycleProd (tau P Λ N) (KLR.size ν + m) d * e P Λ z) =
        ofStendhal P Λ N (π.unit P * lift y * e P Λ z) := fun z => by
      rw [← h.evalT_coord, show h.coord P z (lift y) =
        Finsupp.single 0 (h.coord P z (lift y) 0) from Finsupp.ext fun c => by
          rcases eq_or_ne c 0 with rfl | hc
          · simp
          · rw [Finsupp.single_eq_of_ne hc, (h.coord_mem z (lift y)).2 rfl c hc],
        h.evalT_single, Finsupp.single_eq_same]
      simp
    refine (Finset.sum_congr rfl fun z _ => hz z).trans ?_
    rw [← map_one (ofStendhal P lam ν), π.quotientHom_ofStendhal P, π.hom_one] at hy
    rw [← map_sum, ← Finset.mul_sum, StendhalAlgebra.sum_e, mul_one, map_mul, hlift]
    exact hy

end Canon.Stendhal.AddsLastStrand

namespace KLR

open KLRAlgebra (hi)
open StendhalTriple

variable {I : Type u} {l : ℕ} {lam : Fin (l + 1) → I → ℕ} {ν : Multiset I}

namespace StendhalTriple

/-- An old black strand keeps its position when a red strand is added on the right. -/
theorem blackPos_addRed (s : StendhalTriple (Fin.init lam) ν) (a : Fin (Multiset.card ν)) :
    blackPos (s.addRed lam).kappa a = blackPos s.kappa a := by
  simp only [blackPos, kappaCount, Finset.card_filter, Fin.sum_univ_castSucc,
    addRed_kappa_castSucc, addRed_kappa_last, Fin.val_last, add_right_inj]
  rw [if_neg (by omega), add_zero]

/-- An old red strand keeps its position when a red strand is added on the right. -/
theorem redPos_addRed (s : StendhalTriple (Fin.init lam) ν) (m : Fin l) :
    redPos (s.addRed lam).kappa m.castSucc = redPos s.kappa m := by
  simp [redPos]

/-- The added red strand is the last one. -/
theorem redPos_addRed_last (s : StendhalTriple (Fin.init lam) ν) :
    redPos (s.addRed lam).kappa (Fin.last l) = Multiset.card ν + l := by
  simp [redPos]

/-- Adding a red strand on the right puts a red letter at the end of the word. -/
theorem word_addRed (s : StendhalTriple (Fin.init lam) ν) :
    (s.addRed lam).word = s.word ++ [none] := by
  refine List.ext_getElem? fun p => ?_
  rcases lt_trichotomy p (Multiset.card ν + l) with hp | hp | hp
  · rw [List.getElem?_append_left (by simpa using hp)]
    rcases exists_pos s.kappa hp with ⟨a, rfl⟩ | ⟨m, rfl⟩
    · rw [← blackPos_addRed s a, getElem?_blackPos, blackPos_addRed, getElem?_blackPos,
        addRed_seq]
    · rw [← redPos_addRed s m, getElem?_redPos, redPos_addRed, getElem?_redPos]
  · subst hp
    rw [List.getElem?_append_right (by simp), ← redPos_addRed_last s, getElem?_redPos,
      redPos_addRed_last]
    simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

variable {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

/-- Adding a red strand on the right is placing a red strand last. -/
theorem toTriple_addRed (s : StendhalTriple (Fin.init lam) ν) :
    (s.addRed lam).toTriple hν =
      (Canon.Stendhal.Placement.lastRed μ lam).place ⟨⟩ (s.toTriple hν) :=
  Canon.Stendhal.Triple.ext (word_addRed s)

end StendhalTriple

namespace TensorProductAlgebra

variable {C : QuantumGroup.CartanDatum I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

section Hom

variable {k : Type v} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsParameterPolynomials C Q)

/-- A triple has one placement with a red strand on the right. -/
theorem idem_lastRed (w : Canon.Stendhal.Triple μ l) :
    (Canon.Stendhal.Placement.lastRed μ lam).idem hQ.toOther w =
      Canon.StendhalAlgebra.e _ lam
        ((Canon.Stendhal.Placement.lastRed μ lam).place ⟨⟩ w) :=
  Fintype.sum_unique (ι := PUnit.{u + 1}) _

/-- The other part of the library's homomorphism on a dot with its idempotent. -/
theorem appendRed_x_mul_e {p : ℕ} (hp : p < Canon.KLR.size μ + l)
    (w : Canon.Stendhal.Triple μ l) :
    Canon.TensorProductAlgebra.appendRed hQ.toOther μ lam
        (Canon.TensorProductAlgebra.ofStendhal _ (Fin.init lam) μ
          (Canon.StendhalAlgebra.x _ (Fin.init lam) μ p *
            Canon.StendhalAlgebra.e _ (Fin.init lam) w)) =
      Canon.TensorProductAlgebra.ofStendhal _ lam μ
        (Canon.StendhalAlgebra.x _ lam μ p * Canon.StendhalAlgebra.e _ lam
          ((Canon.Stendhal.Placement.lastRed μ lam).place ⟨⟩ w)) := by
  rw [Canon.TensorProductAlgebra.appendRed, Canon.Stendhal.Placement.quotientHom_ofStendhal,
    map_mul, Canon.Stendhal.Placement.hom_x _ _ hp, Canon.Stendhal.Placement.hom_e, mul_assoc,
    Canon.Stendhal.Placement.unit_mul_idem, idem_lastRed]
  simp only [Canon.Stendhal.Placement.lastRed, zero_add]

/-- The other part of the library's homomorphism on a crossing with its idempotent. -/
theorem appendRed_tau_mul_e {p : ℕ} (hp : p + 1 < Canon.KLR.size μ + l)
    (w : Canon.Stendhal.Triple μ l) :
    Canon.TensorProductAlgebra.appendRed hQ.toOther μ lam
        (Canon.TensorProductAlgebra.ofStendhal _ (Fin.init lam) μ
          (Canon.StendhalAlgebra.tau _ (Fin.init lam) μ p *
            Canon.StendhalAlgebra.e _ (Fin.init lam) w)) =
      Canon.TensorProductAlgebra.ofStendhal _ lam μ
        (Canon.StendhalAlgebra.tau _ lam μ p * Canon.StendhalAlgebra.e _ lam
          ((Canon.Stendhal.Placement.lastRed μ lam).place ⟨⟩ w)) := by
  rw [Canon.TensorProductAlgebra.appendRed, Canon.Stendhal.Placement.quotientHom_ofStendhal,
    map_mul, Canon.Stendhal.Placement.hom_tau _ _ hp, Canon.Stendhal.Placement.hom_e, mul_assoc,
    Canon.Stendhal.Placement.unit_mul_idem, idem_lastRed]
  simp only [Canon.Stendhal.Placement.lastRed, zero_add]

/-- Through the isomorphisms of the tensor product algebras, the two homomorphisms that add a
red strand on the right are the same. -/
theorem otherEquiv_redStrandHom (z : TensorProductAlgebra Q (Fin.init lam) ν) :
    otherEquiv hQ lam hν (redStrandFunctors.hom Q lam ν z) =
      Canon.TensorProductAlgebra.appendRed hQ.toOther μ lam
        (otherEquiv hQ (Fin.init lam) hν z) := by
  obtain ⟨y, rfl⟩ := mk_surjective Q (Fin.init lam) z
  let f : StendhalAlgebra Q (Fin.init lam) ν →ₙₐ[k]
      Canon.TensorProductAlgebra hQ.toOther lam μ :=
    (((toOther hQ lam hν).toNonUnitalAlgHom).comp (redStrandFunctors.hom Q lam ν)).comp
      (mk Q (Fin.init lam)).toNonUnitalAlgHom
  let g : StendhalAlgebra Q (Fin.init lam) ν →ₙₐ[k]
      Canon.TensorProductAlgebra hQ.toOther lam μ :=
    (Canon.TensorProductAlgebra.appendRed hQ.toOther μ lam).comp
      (((toOther hQ (Fin.init lam) hν).comp (mk Q (Fin.init lam))).toNonUnitalAlgHom)
  have hc : Canon.KLR.size μ + l = Multiset.card ν + l := size_add_eq hν
  show f y = g y
  refine DFunLike.congr_fun (StendhalAlgebra.nonUnitalAlgHom_ext (f := f) (g := g) ?_ ?_ ?_ ?_ ?_) y
  · intro s
    show toOther hQ lam hν (redStrandFunctors.hom Q lam ν
        (mk Q (Fin.init lam) (StendhalAlgebra.idem Q (Fin.init lam) s))) =
      Canon.TensorProductAlgebra.appendRed hQ.toOther μ lam
        (toOther hQ (Fin.init lam) hν
          (mk Q (Fin.init lam) (StendhalAlgebra.idem Q (Fin.init lam) s)))
    rw [redStrandFunctors.hom_mk, StendhalAlgebra.addRed_idem, toOther_mk,
      StendhalAlgebra.toOther_idem, toOther_mk, StendhalAlgebra.toOther_idem, toTriple_addRed hν]
    exact (Canon.TensorProductAlgebra.appendRed_e hQ.toOther μ lam _).symm
  · intro a s
    show toOther hQ lam hν (redStrandFunctors.hom Q lam ν
        (mk Q (Fin.init lam) (StendhalAlgebra.dot Q (Fin.init lam) a s))) =
      Canon.TensorProductAlgebra.appendRed hQ.toOther μ lam
        (toOther hQ (Fin.init lam) hν
          (mk Q (Fin.init lam) (StendhalAlgebra.dot Q (Fin.init lam) a s)))
    rw [redStrandFunctors.hom_mk, StendhalAlgebra.addRed_dot, toOther_mk,
      StendhalAlgebra.toOther_dot, toOther_mk, StendhalAlgebra.toOther_dot,
      appendRed_x_mul_e hQ (hc ▸ blackPos_lt s.kappa a), toTriple_addRed hν, blackPos_addRed]
  · intro a s h
    show toOther hQ lam hν (redStrandFunctors.hom Q lam ν
        (mk Q (Fin.init lam) (StendhalAlgebra.cross Q (Fin.init lam) a s h))) =
      Canon.TensorProductAlgebra.appendRed hQ.toOther μ lam
        (toOther hQ (Fin.init lam) hν
          (mk Q (Fin.init lam) (StendhalAlgebra.cross Q (Fin.init lam) a s h)))
    rw [redStrandFunctors.hom_mk, StendhalAlgebra.addRed_cross, toOther_mk,
      StendhalAlgebra.toOther_cross, toOther_mk, StendhalAlgebra.toOther_cross,
      appendRed_tau_mul_e hQ (hc ▸ h.blackPos_hi ▸ blackPos_lt s.kappa (hi a)),
      toTriple_addRed hν, blackPos_addRed]
  · intro m s t h
    show toOther hQ lam hν (redStrandFunctors.hom Q lam ν
        (mk Q (Fin.init lam) (StendhalAlgebra.up Q (Fin.init lam) h))) =
      Canon.TensorProductAlgebra.appendRed hQ.toOther μ lam
        (toOther hQ (Fin.init lam) hν
          (mk Q (Fin.init lam) (StendhalAlgebra.up Q (Fin.init lam) h)))
    rw [redStrandFunctors.hom_mk, StendhalAlgebra.addRed_up, toOther_mk,
      StendhalAlgebra.toOther_up, toOther_mk, StendhalAlgebra.toOther_up,
      appendRed_tau_mul_e hQ (hc ▸ h.blackPos_strand ▸ blackPos_lt s.kappa h.strand),
      toTriple_addRed hν, redPos_addRed]
  · intro m s t h
    show toOther hQ lam hν (redStrandFunctors.hom Q lam ν
        (mk Q (Fin.init lam) (StendhalAlgebra.down Q (Fin.init lam) h))) =
      Canon.TensorProductAlgebra.appendRed hQ.toOther μ lam
        (toOther hQ (Fin.init lam) hν
          (mk Q (Fin.init lam) (StendhalAlgebra.down Q (Fin.init lam) h)))
    rw [redStrandFunctors.hom_mk, StendhalAlgebra.addRed_down, toOther_mk,
      StendhalAlgebra.toOther_down, toOther_mk, StendhalAlgebra.toOther_down,
      appendRed_tau_mul_e hQ (hc ▸ h.blackPos_strand ▸ blackPos_lt s.kappa h.strand),
      toTriple_addRed hν, redPos_addRed]

end Hom

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [hQ : Fact (IsParameterPolynomials C Q)] (lam : Fin (l + 1) → I → ℕ)

include hQ in
/-- The restriction of the regular module along an added red strand is finitely generated and
projective. -/
theorem isFGProjective_restrict_regular_red (ν : Multiset I) :
    GradedModuleCatB.isFGProjective
      (grading C.pairing (fun i => (C.d i : ℤ)) Q (Fin.init lam) ν)
      ((GradedModuleCatB.restrict
        (𝒜 := grading C.pairing (fun i => (C.d i : ℤ)) Q (Fin.init lam) ν)
        (ℬ := grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)
        (redStrandFunctors.hom Q lam ν)
        fun _ _ h => redStrandFunctors.hom_mem_grading Q lam ν C.pairing
          (fun i => (C.d i : ℤ)) h).obj
        (GradedModuleCatB.regular (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))) := by
  classical
  have hν : Finsupp.toMultiset (Multiset.toFinsupp ν) = ν := Multiset.toFinsupp_toMultiset ν
  let e := otherEquiv hQ.out (Fin.init lam) hν
  let f := otherEquiv hQ.out lam hν
  obtain ⟨b, c, hlin, hsum⟩ :=
    (Canon.Stendhal.addsLastStrandLastRed lam (Multiset.toFinsupp ν)).exists_coords hQ.out.toOther
  refine GradedModuleCatB.isFGProjective_restrict_regular_of_coords _ _ (fun j => f.symm (b j))
    (AddMonoidHom.mk' (fun y j => e.symm (c (f y) j)) fun y y' => funext fun j => by simp)
    (fun a y => funext fun j => ?_) fun y hy => f.injective ?_
  · show e.symm (c (f (redStrandFunctors.hom Q lam ν a * y)) j) = a * e.symm (c (f y) j)
    rw [map_mul f, otherEquiv_redStrandHom hν hQ.out a]
    refine (congrArg (fun v => e.symm (v j)) (hlin (e a) (f y))).trans ?_
    show e.symm (e a * c (f y) j) = _
    rw [map_mul, e.symm_apply_apply]
  · have hy' := hy
    apply_fun f at hy'
    rw [map_mul f] at hy'
    change f (redStrandFunctors.hom Q lam ν 1) * f y = f y at hy'
    rw [otherEquiv_redStrandHom hν hQ.out 1, map_one] at hy'
    rw [map_sum]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (hsum (f y) hy')
    show f (redStrandFunctors.hom Q lam ν (e.symm (c (f y) j)) * f.symm (b j)) = _
    rw [map_mul f, otherEquiv_redStrandHom hν hQ.out, f.apply_symm_apply]
    show _ * b j = _
    rw [e.apply_symm_apply]
    rfl

include hQ in
/-- Restriction along an added red strand carries finitely generated projective modules to
finitely generated projective modules. -/
theorem isFGProjective_redStrandFunctors_snd_obj (ν : Multiset I)
    {M : GradedModuleCatB (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)}
    (hM : GradedModuleCatB.isFGProjective _ M) :
    GradedModuleCatB.isFGProjective _
      ((redStrandFunctors C.pairing (fun i => (C.d i : ℤ)) Q lam ν).2.obj M) :=
  GradedModuleCatB.isFGProjective_restrict_obj _ _
    (isFGProjective_restrict_regular_red Q lam ν) hM

end TensorProductAlgebra

end KLR

end
