import Canon.FoamCategories.Webster.Proofs.CupFirst.Action
import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxSubmodule
import Canon.FoamCategories.Webster.Proofs.CupFirst.Killed
import Canon.FoamCategories.Webster.Proofs.RedKLR.OrderedColours
import Canon.FoamCategories.Webster.Proofs.RedKLR.SlideMove
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The cup at the first place is induced from the box

Granted that only the box is killed below one place, the diagrams from a triple up to the box and
the strands beside it, juxtaposed, go to zero in the bimodule of a cup at the first place exactly
when they are killed in the box or vanish beside it.

## Main definitions

* `FloerLinks.Webster.CupFirst.KeepsOrders`: sequences whose shuffles keep the red orders.

## Main statements

* `FloerLinks.Webster.CupFirst.frontClass_eq_zero_iff`: the kernel of the juxtapositions.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redIdeal blackFirst Triple toSeq_mul_redUnit
  redUnit_mul_toSeq cornerMap_eq_zero_iff extParams)
open FloerLinks.Webster.Stendhal (insertBox frame frameKilled placedKilled violatedPart
  boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

/-- The unit of triples and a sequence of the box that is none, beside a triple, are apart. -/
theorem redUnit_mul_boxJoin_one {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
    {P : Canon.KLRParameters D k} {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ} :
    redUnit P Lam (μ + g) * boxJoin 0 Lam P μ g
        (1 ⊗ₜ redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ) =
      boxJoin 0 Lam P μ g
        (redUnit P _ g ⊗ₜ redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ) := by
  set u := redUnit P (boxLabels Lam (0 : Fin (l + 1))) g with hu
  suffices h : redUnit P Lam (μ + g) * boxJoin 0 Lam P μ g
      ((1 - u) ⊗ₜ redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ) = 0 by
    rwa [TensorProduct.sub_tmul, map_sub, mul_sub,
      (redUnit_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl).1, sub_eq_zero] at h
  have h1 : 1 - u = ∑ a, (1 - u) * Canon.KLR.e (extParams P _) a := by
    rw [← Finset.mul_sum, Canon.KLR.sum_e, mul_one]
  rw [h1, show redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ = ∑ z : Triple μ l,
      Canon.KLR.e (extParams P _) z.toSeq from rfl, TensorProduct.sum_tmul,
    map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [TensorProduct.tmul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ha : ∃ z : Triple g 2, z.toSeq = a
  · obtain ⟨z, rfl⟩ := ha
    rw [sub_mul, one_mul, hu, redUnit_mul_toSeq, sub_self, TensorProduct.zero_tmul, map_zero,
      mul_zero]
  · have hne : ∀ z : Triple g 2, z.toSeq ≠ a := fun z hz => ha ⟨z, hz⟩
    have hua : u * Canon.KLR.e (extParams P _) a = 0 := by
      rw [hu, redUnit, Finset.sum_mul]
      exact Finset.sum_eq_zero fun z _ => Canon.KLR.e_mul_of_ne _ (hne z)
    rw [sub_mul, one_mul, hua, sub_zero, boxJoin_tmul, embedIso_e, embedIso_e,
      Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e, redUnit, Finset.sum_mul]
    refine Finset.sum_eq_zero fun W _ => Canon.KLR.e_mul_of_ne _ fun hW => ha ?_
    have hv : W.toSeq.1 = a.1.map (strandColour I (boxColour (0 : Fin (l + 1)))) ++
        (embedSeq (restColour (0 : Fin (l + 1))) μ t).1 := congrArg Canon.KLR.Seq.val hW
    have hsub := pairwise_getRight_of_sublist W
      (L := a.1.map (strandColour I (boxColour (0 : Fin (l + 1))))) (hv ▸
        List.sublist_append_left _ _)
    obtain ⟨z, hz⟩ := exists_embedSeq_eq (strictMono_boxColour (j := (0 : Fin (l + 1))))
      (Canon.KLR.seqEquiv (strandColour I (boxColour (0 : Fin (l + 1)))) rfl a) hsub
    exact ⟨z, (Canon.KLR.seqEquiv _ rfl).injective hz⟩

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)] (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] in
/-- A sum of caps in front goes to zero exactly when the box kills each. -/
theorem frontClass_eq_zero_iff' (hmod : HasCapModules C Q D w lamPlus 0 ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    frontClass C Q D w lamPlus ν z = 0 ↔ ∀ t, z ∈ boxKilled C Q D w (frontPlace t) := by
  refine ⟨fun h t => (hmod (frontPlace t)).1 z |>.1 ?_, fun h => ?_⟩
  · have h' := Submodule.smul_mem (capRelations C Q D w lamPlus 0 ν)
      (TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) t ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)))
      ((Submodule.Quotient.mk_eq_zero _).1 h)
    rw [smul_eq_mul, Finset.mul_sum, Finset.sum_eq_single t] at h'
    · rw [tmul_one_mul_capTensor, mul_one] at h'
      convert h' using 1
      rw [capTensor, capTensor, one_mul]
      exact congrArg (· ⊗ₜ _) (TensorProductAlgebra.idem_mul_idem Q _ t).symm
    · intro t' _ hne
      rw [tmul_one_mul_capTensor, mul_one, capTensor]
      show (TensorProductAlgebra.idem Q _ t * TensorProductAlgebra.idem Q _ t') ⊗ₜ _ = _
      rw [TensorProductAlgebra.idem_mul_idem_of_ne Q _ (Ne.symm hne), TensorProduct.zero_tmul]
    · simp
  · exact (Submodule.Quotient.mk_eq_zero _).2
      (sum_mem fun t _ => capTensor_mem_capRelations (h t))

omit [Fintype I] in
/-- What the frame in front kills is killed on coloured strands. -/
theorem boxJoin_mul_mem_killed (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    {y : Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g)}
    (hy : y ∈ frameKilled hQ.toOther lamPlus (boxRelations C Q D w lamPlus 0 hg hQ)
      (isGap_pos_add hν (frontPlace t))) :
    ∀ r, cornerValue hQ.toOther lamPlus (μ + g) r = y →
      (Canon.KLR.weightCast (extParams hQ.toOther lamPlus)
          (embedContent_add (0 : Fin (l + 1)) μ g)).symm
        (boxJoin 0 lamPlus hQ.toOther μ g (redUnit hQ.toOther _ g ⊗ₜ
            Canon.KLR.e _ (t.toTriple hν).toSeq) * r * redUnit hQ.toOther lamPlus (μ + g)) ∈
        juxtaposedKilled hQ.toOther lamPlus 0 μ g (boxSubmodule C Q D w lamPlus hg hQ) := by
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lamPlus) (embedContent_add (0 : Fin (l +
    1)) μ g)
  set K := juxtaposedKilled hQ.toOther lamPlus 0 μ g (boxSubmodule C Q D w lamPlus hg hQ)
  set U := redUnit hQ.toOther lamPlus (μ + g) with hU
  set b := boxJoin 0 lamPlus hQ.toOther μ g
    (redUnit hQ.toOther _ g ⊗ₜ Canon.KLR.e _ (t.toTriple hν).toSeq) with hb
  have hUU : U * U = U := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have hbU : b * U = b := boxJoin_redUnit_mul_redUnit rfl _
  have hbb : b * b = b := by
    rw [hb, ← boxJoin_mul_tmul, (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq,
      Canon.KLR.e_mul_self]
  have hfront : ∀ r, φ.symm (b * r) = Canon.KLR.concatUnit _ _ _ * φ.symm (b * r) := fun r => by
    rw [hb, boxJoin_tmul, map_mul, AlgEquiv.symm_apply_apply, ← mul_assoc,
      Canon.KLR.concatUnit_mul_juxtapose]
  -- what has the value zero
  have hzero : ∀ r, cornerValue hQ.toOther lamPlus (μ + g) r ∈ violatedPart hQ.toOther lamPlus →
      φ.symm (b * r * U) ∈ K := fun r hr => by
    have h' : U * r * U ∈ blackFirst hQ.toOther lamPlus (μ + g) ⊔
        (redIdeal hQ.toOther lamPlus (μ + g)).restrictScalars k :=
      cornerMap_eq_zero_iff.1 ((ofStendhal_cornerValue r).symm.trans hr)
    rw [show b * r * U = b * (U * r * U) by simp only [← mul_assoc, hbU], hfront, ← mul_one (_ * _)]
    refine concatUnit_mul_mem_killed
      (fun v hv => mem_boxSubmodule_of_ofStendhal_eq_zero hg hQ hv) ?_ 1
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 h'
    rw [← hpq, mul_add]
    exact Submodule.add_mem_sup
      (by simpa using Canon.Stendhal.mul_mul_mem_blackFirst hp b 1) (Ideal.mul_mem_left _ b hq)
  have hsub : ∀ {r r'}, cornerValue hQ.toOther lamPlus (μ + g) r =
      cornerValue hQ.toOther lamPlus (μ + g) r' → φ.symm (b * r' * U) ∈ K →
      φ.symm (b * r * U) ∈ K := fun {r r'} he hr => by
    have := hzero (r - r') (by rw [map_sub, he, sub_self]; exact zero_mem _)
    rw [mul_sub, sub_mul, map_sub] at this
    simpa using add_mem this hr
  obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := Submodule.mem_sup.1 hy
  clear hy
  suffices h : ∀ r, cornerValue hQ.toOther lamPlus (μ + g) r = y₁ → φ.symm (b * r * U) ∈ K by
    intro r hr
    obtain ⟨r₁, hr₁⟩ := cornerValue_surjective y₁
    have h2 := hzero (r - r₁) (by rw [map_sub, hr, hr₁, add_sub_cancel_left]; exact h₂)
    rw [mul_sub, sub_mul, map_sub] at h2
    simpa using add_mem h2 (h r₁ hr₁)
  clear h₂
  induction h₁ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl | ⟨rb, hrb, rfl⟩⟩ := hy
    · obtain ⟨rz, rfl⟩ := cornerValue_surjective z
      intro r hr
      refine hsub (r' := (U - b) * U * rz) ?_ ?_
      · rw [hr, cornerValue_mul, map_sub, cornerValue_redUnit]
        exact congrArg (fun e => (1 - e) * _)
          (cornerValue_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl (t.toTriple hν)).symm
      · rw [← mul_assoc, ← mul_assoc, mul_sub, hbU, hbb, sub_self, zero_mul, zero_mul, zero_mul,
          map_zero]
        exact zero_mem _
    · obtain ⟨rz, rfl⟩ := cornerValue_surjective z
      obtain ⟨x, rfl⟩ := cornerValue_surjective rb
      intro r hr
      set u := redUnit hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g with hu
      set E := Canon.KLR.e (extParams hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))))
        (t.toTriple hν).toSeq with hE
      have huu : u * u = u := (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq
      refine hsub (r' := boxJoin 0 lamPlus hQ.toOther μ g ((u * x * u) ⊗ₜ E) * U * rz) ?_ ?_
      · rw [hr, cornerValue_mul]
        exact congrArg (· * _) (cornerValue_boxJoin (j := (0 : Fin (l + 1))) rfl (t.toTriple hν)
          x).symm
      · rw [← mul_assoc b, ← mul_assoc b, hb, ← boxJoin_mul_tmul, Canon.KLR.e_mul_self,
          ← mul_assoc, ← mul_assoc, huu, boxJoin_tmul, map_mul, map_mul, map_mul,
          AlgEquiv.symm_apply_apply]
        refine mul_mem_juxtaposeKilled _ _ (mul_mem_juxtaposeKilled _ _
          (mul_mem_juxtaposeKilled _ _ (juxtapose_mem_killed (Or.inl
            (mem_boxKilledColours.2 fun c => ?_))) _) _) _
        rw [show u * x * u * c = (u * x * u) * u * c by rw [mul_assoc (u * x) u u, huu],
          cornerValue_mul, cornerValue_redUnit_mul_mul]
        exact mul_mem_boxSubmodule hg hQ hrb _
  | zero =>
    intro r hr
    exact hzero r (by rw [hr]; exact zero_mem _)
  | add y y' _ _ h h' =>
    intro r hr
    obtain ⟨r₁, hr₁⟩ := cornerValue_surjective y
    obtain ⟨r₂, hr₂⟩ := cornerValue_surjective y'
    refine hsub (r' := r₁ + r₂) (by rw [hr, map_add, hr₁, hr₂]) ?_
    rw [mul_add, add_mul, map_add]
    exact add_mem (h r₁ hr₁) (h' r₂ hr₂)
  | smul c y _ h =>
    intro r hr
    obtain ⟨r₁, hr₁⟩ := cornerValue_surjective y
    refine hsub (r' := c • r₁) (by rw [hr, map_smul, hr₁]) ?_
    rw [mul_smul_comm, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ c (h r₁ hr₁)

omit [Fintype I] in
/-- A diagram killed in the box, beside a triple, goes to zero above any diagram. -/
theorem frontClass_boxJoin_of_mem (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    {x : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g}
    (hx : x ∈ boxKilledColours hQ.toOther lamPlus 0 g (boxSubmodule C Q D w lamPlus hg hQ))
    (r : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    frontClass C Q D w lamPlus ν (belowValue C Q w lamPlus hν hg hQ
      (boxJoin 0 lamPlus hQ.toOther μ g
        ((redUnit hQ.toOther _ g * x * redUnit hQ.toOther _ g) ⊗ₜ
          Canon.KLR.e _ (t.toTriple hν).toSeq) * r)) = 0 := by
  set u := redUnit hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g with hu
  set E := Canon.KLR.e (extParams hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))))
    (t.toTriple hν).toSeq with hE
  have huu : u * u = u := (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq
  have hxU : boxJoin 0 lamPlus hQ.toOther μ g ((u * x * u) ⊗ₜ E) =
      boxJoin 0 lamPlus hQ.toOther μ g ((u * x * u) ⊗ₜ E) * redUnit hQ.toOther lamPlus (μ + g) := by
    rw [show ((u * x * u) ⊗ₜ[k] E) = ((u * x * u) * u) ⊗ₜ[k] (E * E) by
        rw [mul_assoc (u * x) u u, huu, hE, Canon.KLR.e_mul_self],
      boxJoin_mul_tmul, mul_assoc _ (boxJoin 0 lamPlus hQ.toOther μ g (u ⊗ₜ E)), hu, hE,
      boxJoin_redUnit_mul_redUnit (j := (0 : Fin (l + 1))) rfl]
  rw [hxU, belowValue, LinearMap.comp_apply, cornerValue_mul, AlgHom.toLinearMap_apply, map_mul,
    cornerValue_boxJoin (j := (0 : Fin (l + 1))) rfl]
  have hmem : toBelow C Q w lamPlus 0 hν hg hQ
      ((frame lamPlus g (isGap_pos_add hν (frontPlace t))).hom hQ.toOther
        (cornerValue hQ.toOther _ g x)) ∈ boxKilled C Q D w (frontPlace t) := by
    refine toBelow_mem_boxKilled hν hg hQ _ (Submodule.mem_sup_left (Submodule.subset_span
      ⟨1, .inr ⟨cornerValue hQ.toOther _ g x, ?_, (mul_one _).symm⟩⟩))
    have := mem_boxKilledColours.1 hx 1
    rwa [mul_one] at this
  set v := toBelow C Q w lamPlus 0 hν hg hQ (cornerValue hQ.toOther lamPlus (μ + g) r)
  set h₀ := toBelow C Q w lamPlus 0 hν hg hQ
    ((frame lamPlus g (isGap_pos_add hν (frontPlace t))).hom hQ.toOther
      (cornerValue hQ.toOther _ g x)) with hh₀
  have hunit : frontUnit hν hg hQ t * h₀ = h₀ := by
    rw [hh₀, frontUnit, ← map_mul, ← Canon.Stendhal.Placement.hom_one,
      ← map_mul ((frame lamPlus g (isGap_pos_add hν (frontPlace t))).hom hQ.toOther), one_mul]
  show frontClass C Q D w lamPlus ν (h₀ * v) = 0
  rw [← hunit, mul_assoc, frontClass_frontUnit_mul, Submodule.Quotient.mk_eq_zero]
  refine capTensor_mem_capRelations ?_
  rw [← op_smul_eq_mul]
  exact Submodule.smul_mem _ _ hmem

omit [Fintype I] in
/-- A diagram killed in one part goes to zero below the box and above any diagram. -/
theorem frontClass_boxJoin_mul_eq_zero
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    {x : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g}
    {y : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ}
    (hxu : x * redUnit hQ.toOther _ g = x)
    (hye : y * Canon.KLR.e _ (t.toTriple hν).toSeq = y)
    (hxy : x ∈ boxKilledColours hQ.toOther lamPlus 0 g (boxSubmodule C Q D w lamPlus hg hQ) ∨
      y ∈ restKilled hQ.toOther lamPlus 0 μ) (W : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    frontClass C Q D w lamPlus ν (belowValue C Q w lamPlus hν hg hQ
      (boxJoin 0 lamPlus hQ.toOther μ g (x ⊗ₜ (redUnit hQ.toOther _ μ * y)) * W)) = 0 := by
  set u := redUnit hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g with hu
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  have huu : u * u = u := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have huu' : u' * u' = u' := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  set E := Canon.KLR.e (extParams hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))))
    (t.toTriple hν).toSeq with hE
  have hEu : E * u' = E := toSeq_mul_redUnit _
  have huE : u' * E = E := redUnit_mul_toSeq _
  have hyu : y * u' = y := by rw [← hye, mul_assoc, hEu]
  have hmid : redUnit hQ.toOther lamPlus (μ + g) * boxJoin 0 lamPlus hQ.toOther μ g (x ⊗ₜ (u' *
    y)) =
      boxJoin 0 lamPlus hQ.toOther μ g (u ⊗ₜ (u' * y * u')) *
        boxJoin 0 lamPlus hQ.toOther μ g ((u * x * u) ⊗ₜ E) := by
    have e1 : boxJoin 0 lamPlus hQ.toOther μ g (x ⊗ₜ (u' * y)) =
        boxJoin 0 lamPlus hQ.toOther μ g (1 ⊗ₜ u') * boxJoin 0 lamPlus hQ.toOther μ g (x ⊗ₜ y) := by
      rw [← boxJoin_mul_tmul, one_mul]
    rw [e1, ← mul_assoc, redUnit_mul_boxJoin_one, ← boxJoin_mul_tmul, ← boxJoin_mul_tmul,
      mul_assoc (u' * y) u' E, huE, mul_assoc u' y E, hye, mul_assoc u x u, hxu, ← mul_assoc, huu]
  rw [belowValue, LinearMap.comp_apply, ← cornerValue_redUnit_mul, ← mul_assoc, hmid, mul_assoc,
    ← cornerValue_redUnit_boxJoin_mul, AlgHom.toLinearMap_apply, map_mul]
  show frontClass C Q D w lamPlus ν
    (restBelow C Q w lamPlus hν hg hQ y * belowValue C Q w lamPlus hν hg hQ _) = 0
  rw [← tmul_one_smul_frontClass]
  rcases hxy with hx | hy
  · rw [frontClass_boxJoin_of_mem hν hg hQ t hx, smul_zero]
  · have h0 : topValue Q lamPlus hν hQ y = 0 := by
      obtain ⟨p, hp, p', hp', he⟩ := Submodule.mem_sup.1 hy
      rw [topValue, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
      show (TensorProductAlgebra.otherEquiv hQ _ hν).symm (Canon.Stendhal.cornerMap hQ.toOther _
        μ y) = 0
      rw [← he, map_add, Canon.Stendhal.cornerMap_eq_zero_of_mem_blackFirst hp,
        Canon.Stendhal.cornerMap_eq_zero_of_mem_redIdeal hp', add_zero, map_zero]
    rw [h0, TensorProduct.zero_tmul, zero_smul]

variable {s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
    embedContent (restColour (0 : Fin (l + 1))) μ l)}
  {S : Triple (μ + g) (l + 2)}

variable (lamPlus μ g) in
/-- The diagrams with a triple above the strands beside the box. -/
abbrev restTop : Canon.KLR.KLRAlgebra (extParams hQ.toOther lamPlus)
    (embedContent (boxColour (0 : Fin (l + 1))) g 2 + embedContent (restColour (0 : Fin (l + 1)))
      μ l) :=
  Canon.KLR.juxtapose _ _ _
    (1 ⊗ₜ embedIso _ μ (redValue_restColour 0 lamPlus) (redUnit hQ.toOther _ μ))

/-- A colour sequence whose shuffles into the box and the other strands keep the orders of their
red colours. -/
def KeepsOrders (s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
    embedContent (restColour (0 : Fin (l + 1))) μ l)) : Prop :=
  ∀ f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (l + 1))) g 2)
      (embedContent (restColour (0 : Fin (l + 1))) μ l) s,
    (∃ zl, embedSeq (boxColour (0 : Fin (l + 1))) g zl = f.leftSeq) ∧
      ∃ zr, embedSeq (restColour (0 : Fin (l + 1))) μ zr = f.rightSeq

omit [Fintype I] [Field k] [Fact (IsParameterPolynomials C Q)] in
/-- The sequence of a triple keeps them. -/
theorem keepsOrders_of_toSeq (hs : s.1 = S.toSeq.1) : KeepsOrders s := fun f =>
  ⟨exists_embedSeq_eq (strictMono_boxColour (j := (0 : Fin (l + 1)))) f.leftSeq
    (pairwise_getRight_of_sublist S (hs ▸ leftPart_sublist f.1 s.1)),
  exists_embedSeq_eq (strictMono_restColour (j := (0 : Fin (l + 1)))) f.rightSeq
    (pairwise_getRight_of_sublist S (hs ▸ rightPart_sublist f.1 s.1))⟩

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A linear map that vanishes below juxtapositions killed in one part vanishes below all that is
killed, at a sequence that keeps the orders. -/
theorem map_juxtaposedKilled_eq_zero {M : Type*} [AddCommGroup M] [Module k M]
    {R : Submodule k (Canon.StendhalAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g)}
    (Λ : RedAlgebra hQ.toOther lamPlus (μ + g) →ₗ[k] M)
    (hΛ : ∀ (z : Triple μ l) x y,
      x * redUnit hQ.toOther _ g = x → y * Canon.KLR.e _ z.toSeq = y →
        (x ∈ boxKilledColours hQ.toOther lamPlus 0 g R ∨ y ∈ restKilled hQ.toOther lamPlus 0 μ) →
          ∀ W, Λ (boxJoin 0 lamPlus hQ.toOther μ g (x ⊗ₜ (redUnit hQ.toOther _ μ * y)) * W) = 0)
    (hs : KeepsOrders s) {r : Canon.KLR.KLRAlgebra (extParams hQ.toOther lamPlus) _}
    (h : restTop lamPlus μ g hQ * r * Canon.KLR.e _ s ∈
      juxtaposedKilled hQ.toOther lamPlus 0 μ g R) :
    Λ (Canon.KLR.weightCast _ (embedContent_add (0 : Fin (l + 1)) μ g)
      (restTop lamPlus μ g hQ * r * Canon.KLR.e _ s)) = 0 := by
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lamPlus)
    (embedContent_add (0 : Fin (l + 1)) μ g)
  set ρ := embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)) lamPlus) with hρ
  set σ := embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)) lamPlus) with hσ
  -- one juxtaposition
  have hone : ∀ x y, x ∈ boxKilledColours hQ.toOther lamPlus 0 g R ∨
      y ∈ restKilled hQ.toOther lamPlus 0 μ → ∀ r', Λ (φ (restTop lamPlus μ g hQ *
        (Canon.KLR.juxtapose _ _ _ (σ x ⊗ₜ ρ y) * r') * Canon.KLR.e _ s)) = 0 := by
    intro x y hxy r'
    obtain ⟨d, hd⟩ := Canon.KLR.exists_shuffle_sum (P := extParams hQ.toOther lamPlus)
      (ν := embedContent (boxColour (0 : Fin (l + 1))) g 2)
      (ν' := embedContent (restColour (0 : Fin (l + 1))) μ l) s r'
    have hsplit : restTop lamPlus μ g hQ *
        (Canon.KLR.juxtapose _ _ _ (σ x ⊗ₜ ρ y) * r') * Canon.KLR.e _ s =
        Canon.KLR.juxtapose _ _ _ (σ x ⊗ₜ ρ (redUnit hQ.toOther _ μ * y)) *
          (Canon.KLR.concatUnit _ _ _ * r' * Canon.KLR.e _ s) := by
      rw [restTop, ← mul_assoc (Canon.KLR.juxtapose _ _ _ _), ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul, ← mul_assoc, ← mul_assoc,
        Canon.KLR.juxtapose_mul_concatUnit]
    rw [hsplit, hd, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun f _ => ?_
    obtain ⟨⟨zl, hzl⟩, zr, hzr⟩ := hs f
    generalize d f = c
    rw [← mul_assoc, ← map_mul]
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c c' hc hc' => simp only [add_mul, mul_add, map_add, hc, hc', add_zero]
    | tmul a b =>
      obtain ⟨a, rfl⟩ := σ.surjective a
      obtain ⟨b, rfl⟩ := ρ.surjective b
      rw [← hzl, ← hzr, embedSeq, embedSeq,
        ← embedIso_e hQ.toOther g (redValue_boxColour 0 lamPlus),
        ← embedIso_e hQ.toOther μ (redValue_restColour 0 lamPlus), ← hσ, ← hρ,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul σ,
        ← map_mul σ, ← map_mul ρ, ← map_mul ρ, map_mul φ, hσ, hρ, ← boxJoin_tmul, ← mul_assoc,
        ← mul_assoc, mul_assoc (redUnit hQ.toOther _ μ * y) b,
        mul_assoc (redUnit hQ.toOther _ μ) y]
      refine hΛ zr _ _ (by rw [mul_assoc, toSeq_mul_redUnit])
        (by rw [mul_assoc, mul_assoc, Canon.KLR.e_mul_self]) ?_ _
      rcases hxy with hx | hy
      · exact Or.inl (mul_mem_boxKilledColours (mul_mem_boxKilledColours hx _) _)
      · refine Or.inr ?_
        simpa using mul_mul_mem_restKilled hy 1 (b * Canon.KLR.e _ zr.toSeq)
  suffices ∀ q ∈ juxtaposedKilled hQ.toOther lamPlus 0 μ g R,
      ∀ z, Λ (φ (restTop lamPlus μ g hQ * (q * z) * Canon.KLR.e _ s)) = 0 by
    have e := this _ h 1
    have hJJ : restTop lamPlus μ g hQ * restTop lamPlus μ g hQ = restTop lamPlus μ g hQ := by
      rw [restTop, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul,
        (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq]
    rwa [mul_one, ← mul_assoc, ← mul_assoc, hJJ, mul_assoc _ _ (Canon.KLR.e _ s),
      Canon.KLR.e_mul_self] at e
  intro q hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨c, r', hc, rfl⟩ := hq
    intro z
    rw [← LinearMap.mem_ker, TensorProduct.map_ker (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _)] at hc
    obtain ⟨c₁, ⟨a₁, rfl⟩, c₂, ⟨a₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
    clear hc
    rw [mul_assoc (Canon.KLR.juxtapose _ _ _ _) r' z]
    generalize r' * z = r''
    rw [map_add, add_mul, mul_add, add_mul, map_add, map_add]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
    · induction a₁ using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [map_add, add_mul, mul_add, ha, ha', add_zero]
      | tmul x y =>
        obtain ⟨x, rfl⟩ := σ.surjective x
        obtain ⟨_, y, hy, rfl⟩ := y
        exact hone x y (Or.inr hy) r''
    · induction a₂ using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [map_add, add_mul, mul_add, ha, ha', add_zero]
      | tmul x y =>
        obtain ⟨y, rfl⟩ := ρ.surjective y
        obtain ⟨_, x, hx, rfl⟩ := x
        exact hone x y (Or.inl hx) r''
  | zero => intro z; simp
  | add a a' _ _ ha ha' =>
    intro z
    rw [add_mul, mul_add, add_mul, map_add, map_add, ha z, ha' z, add_zero]
  | smul c a _ ha =>
    intro z
    rw [smul_mul_assoc, ← mul_smul_comm]
    exact ha (c • z)

omit [Fintype I] in
/-- What goes to zero below the maxima in front is killed. -/
theorem mem_killed_of_frontClass_eq_zero (hmod : HasCapModules C Q D w lamPlus 0 ν)
    (hs : s.1 = S.toSeq.1) (r : Canon.KLR.KLRAlgebra (extParams hQ.toOther lamPlus) _)
    (h : frontClass C Q D w lamPlus ν (belowValue C Q w lamPlus hν hg hQ
      (Canon.KLR.weightCast _ (embedContent_add (0 : Fin (l + 1)) μ g)
        (restTop lamPlus μ g hQ * r * Canon.KLR.e _ s))) = 0) :
    restTop lamPlus μ g hQ * r * Canon.KLR.e _ s ∈
      juxtaposedKilled hQ.toOther lamPlus 0 μ g (boxSubmodule C Q D w lamPlus hg hQ) := by
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lamPlus) (embedContent_add (0 : Fin (l +
    1)) μ g)
  set ρ := embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)) lamPlus)
  set σ := embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)) lamPlus)
  set u := redUnit hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g with hu
  set r' := restTop lamPlus μ g hQ * r * Canon.KLR.e _ s with hr'
  have hend : φ r' * redUnit hQ.toOther lamPlus (μ + g) = φ r' := by
    have hs' : φ (Canon.KLR.e _ s) = Canon.KLR.e _ S.toSeq := by
      rw [Canon.KLR.weightCast_e]
      exact congrArg _ (Canon.KLR.Seq.ext hs)
    rw [hr', map_mul, hs', mul_assoc, toSeq_mul_redUnit]
  have huout : Canon.KLR.juxtapose _ _ _ (σ (1 - u) ⊗ₜ ρ (redUnit hQ.toOther _ μ)) *
      (r * Canon.KLR.e _ s) ∈
        juxtaposedKilled hQ.toOther lamPlus 0 μ g (boxSubmodule C Q D w lamPlus hg hQ) :=
    mul_mem_juxtaposeKilled _ _ (juxtapose_mem_killed (Or.inl (mem_boxKilledColours.2 fun b => by
      rw [← cornerValue_redUnit_mul, ← mul_assoc, mul_sub, mul_one, hu,
        (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq, sub_self, zero_mul, map_zero]
      exact zero_mem _))) _
  have hin : φ.symm (boxJoin 0 lamPlus hQ.toOther μ g (u ⊗ₜ redUnit hQ.toOther _ μ) * φ r') ∈
      juxtaposedKilled hQ.toOther lamPlus 0 μ g (boxSubmodule C Q D w lamPlus hg hQ) := by
    rw [show redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ = ∑ z : Triple μ l,
      Canon.KLR.e (extParams hQ.toOther _) z.toSeq from rfl, TensorProduct.tmul_sum, map_sum,
      Finset.sum_mul, map_sum,
      ← (tripleEquiv (lam := lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν).sum_comp]
    refine sum_mem fun t _ => ?_
    rw [← hend, ← mul_assoc, tripleEquiv_apply]
    exact boxJoin_mul_mem_killed hν hg hQ t ((mem_frameKilled_iff hν hg hQ (frontPlace t) _).2
      ((frontClass_eq_zero_iff' hmod _).1 h t)) _ rfl
  have : r' = Canon.KLR.juxtapose _ _ _ (σ (1 - u) ⊗ₜ ρ (redUnit hQ.toOther _ μ)) *
      (r * Canon.KLR.e _ s) +
        φ.symm (boxJoin 0 lamPlus hQ.toOther μ g (u ⊗ₜ redUnit hQ.toOther _ μ) * φ r') := by
    rw [boxJoin_tmul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, hr', restTop,
      ← mul_assoc (Canon.KLR.juxtapose _ _ _ (σ u ⊗ₜ _)), ← mul_assoc (Canon.KLR.juxtapose _ _ _
        (σ u ⊗ₜ _)),
      ← map_mul (Canon.KLR.juxtapose _ _ _), Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← map_mul ρ, (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq, ← mul_assoc, ← add_mul,
      ← add_mul, ← map_add (Canon.KLR.juxtapose _ _ _), ← TensorProduct.add_tmul, map_sub,
      sub_add_cancel, map_one]
  rw [this]
  exact add_mem huout hin

omit [Fintype I] in
/-- **The cup at the first place is induced from the box.** -/
theorem frontClass_eq_zero_iff (hmod : HasCapModules C Q D w lamPlus 0 ν)
    (hs : s.1 = S.toSeq.1) (r : Canon.KLR.KLRAlgebra (extParams hQ.toOther lamPlus) _) :
    frontClass C Q D w lamPlus ν (belowValue C Q w lamPlus hν hg hQ
        (Canon.KLR.weightCast _ (embedContent_add (0 : Fin (l + 1)) μ g)
          (restTop lamPlus μ g hQ * r * Canon.KLR.e _ s))) = 0 ↔
      restTop lamPlus μ g hQ * r * Canon.KLR.e _ s ∈
        juxtaposedKilled hQ.toOther lamPlus 0 μ g (boxSubmodule C Q D w lamPlus hg hQ) := by
  refine ⟨mem_killed_of_frontClass_eq_zero hν hg hQ hmod hs r, fun h =>
    map_juxtaposedKilled_eq_zero hQ
      (frontClass C Q D w lamPlus ν ∘ₗ belowValue C Q w lamPlus hν hg hQ)
      (fun z x y hx hy hxy W => ?_) (keepsOrders_of_toSeq hs) h⟩
  obtain ⟨t, rfl⟩ := (tripleEquiv (lam := lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν).surjective z
  exact frontClass_boxJoin_mul_eq_zero hν hg hQ t hx hy hxy W

end FloerLinks.Webster.CupFirst

end
