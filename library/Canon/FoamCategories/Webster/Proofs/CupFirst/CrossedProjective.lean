import Canon.FoamCategories.Webster.Proofs.CupFirst.PairRightPart
import Canon.FoamCategories.Webster.Proofs.RedKLR.OrderedColours

/-!
# The cup above two exchanged pairs is projective at the box of the second pair

Let `τ` bring the second pair of red strands to the first places. In the product of the cup at the
first place with the crossings of `τ`, the elements below an arrangement with the box of that pair
in front are, over the colour sequences of the other strands, what is left of the box of the cup
times the diagrams that end in the box of the pair. So they are projective over the algebra of
this box.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_crossedPartEquiv`,
  `FloerLinks.Webster.CupFirst.projective_crossedPart`: one arrangement.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redContent Triple extParams)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
attribute [local instance] instModuleCrossedCup

section Colours

variable {I : Type u} {m : ℕ}

/-- The place of the second pair. -/
abbrev pairPlace (m : ℕ) : Fin (m + 2 + 1) := ⟨2, by omega⟩

/-- The colours beside the second pair are those of the first and of the strands beside both. -/
theorem restColour_pairPlace (c : ℕ) :
    restColour (pairPlace m) (boxColour (0 : Fin (m + 1)) c) = boxColour (0 : Fin (m + 2 + 1)) c ∧
      restColour (pairPlace m) (restColour (0 : Fin (m + 1)) c) =
        restColour (0 : Fin (m + 2 + 1)) (restColour (0 : Fin (m + 1)) c) := by
  have h0 : ∀ {n : ℕ}, restColour (0 : Fin (n + 1)) c = c + 2 := fun {n} =>
    (show restColour (0 : Fin (n + 1)) c = if c < ((0 : Fin (n + 1)) : ℕ) then c else c + 2
      from rfl).trans (if_neg (by simp))
  have h2 : ∀ d, restColour (pairPlace m) d = if d < 2 then d else d + 2 := fun d => rfl
  constructor
  · show _ = if c < 2 then ((0 : Fin (m + 2 + 1)) : ℕ) + c else m + 2 + 2 + c
    rw [h2 (boxColour (0 : Fin (m + 1)) c), show boxColour (0 : Fin (m + 1)) c =
      if c < 2 then ((0 : Fin (m + 1)) : ℕ) + c else m + 2 + c from rfl]
    simp only [Fin.val_zero, zero_add]
    split_ifs <;> omega
  · show _ = if restColour (0 : Fin (m + 1)) c < ((0 : Fin (m + 2 + 1)) : ℕ) then
      restColour (0 : Fin (m + 1)) c else restColour (0 : Fin (m + 1)) c + 2
    rw [h2 (restColour (0 : Fin (m + 1)) c)]
    simp only [h0, Fin.val_zero, Nat.not_lt_zero, if_false]
    rw [if_neg (by omega)]

/-- The strands beside both pairs. -/
abbrev pairsRest (m : ℕ) (μr : I →₀ ℕ) : I ⊕ ℕ →₀ ℕ :=
  (embedContent (restColour (0 : Fin (m + 1))) μr m).mapDomain
    (strandColour I (restColour (0 : Fin (m + 2 + 1))))

variable (μr g : I →₀ ℕ)

/-- The strands beside the first pair. -/
theorem pairsRest_right :
    embedContent (boxColour (pairPlace m)) g 2 + pairsRest m μr =
      embedContent (restColour (0 : Fin (m + 2 + 1))) (μr + g) (m + 2) := by
  rw [← mapDomain_embedContent_pair (j := pairPlace m) rfl g, pairsRest, ← Finsupp.mapDomain_add,
    embedContent_add (0 : Fin (m + 1)) μr g]

/-- The strands beside the second pair. -/
theorem pairsRest_left :
    embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + pairsRest m μr =
      embedContent (restColour (pairPlace m)) (μr + g) (m + 2) := by
  rw [show embedContent (restColour (pairPlace m)) (μr + g) (m + 2) =
      (redContent (μr + g) (m + 2)).mapDomain (strandColour I (restColour (pairPlace m))) from rfl,
    ← embedContent_add (0 : Fin (m + 1)) μr g, Finsupp.mapDomain_add, pairsRest, embedContent,
    embedContent, embedContent, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  refine congrArg₂ (· + ·) (congrArg (Finsupp.mapDomain · _) (funext fun c => ?_))
    (congrArg (Finsupp.mapDomain · _) (funext fun c => ?_))
  · rcases c with i | c
    · rfl
    · exact congrArg Sum.inr (restColour_pairPlace c).1.symm
  · rcases c with i | c
    · rfl
    · exact congrArg Sum.inr (restColour_pairPlace c).2.symm

variable {μr g}

/-- The colours beside both pairs in a shuffle of an arrangement are those of an arrangement. -/
theorem exists_restTriple {v : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 +
      pairsRest m μr)} {t : Triple (μr + g) (m + 2)}
    (hv : v.1 = (embedSeq (restColour (pairPlace m)) (μr + g) t).1)
    (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
      v) :
    ∃ z : Triple μr m, f.rightSeq.1 = ((embedSeq (restColour (0 : Fin (m + 1))) μr z).1).map
      (strandColour I (restColour (0 : Fin (m + 2 + 1)))) := by
  obtain ⟨s, hs⟩ := (Canon.KLR.seqEquiv (strandColour I (restColour (0 : Fin (m + 2 + 1)))) rfl
    ).surjective f.rightSeq
  have hs' : f.rightSeq.1 = s.1.map (strandColour I (restColour (0 : Fin (m + 2 + 1)))) :=
    (congrArg Canon.KLR.Seq.val hs).symm
  have hlist : ∀ (F : ℕ ↪ ℕ) (L : List (I ⊕ ℕ)), (L.map (strandColour I F)).filterMap
      Sum.getRight? = (L.filterMap Sum.getRight?).map F := fun F L =>
    filterMap_getRight_map _ F (fun _ => rfl) (fun _ => rfl) L
  have hinc : (f.rightSeq.1.filterMap Sum.getRight?).Pairwise (· < ·) := by
    refine List.Pairwise.sublist ((rightPart_sublist f.1 v.1).filterMap _) ?_
    rw [hv, show (embedSeq (restColour (pairPlace m)) (μr + g) t).1 =
      t.toSeq.1.map (strandColour I (restColour (pairPlace m))) from rfl, hlist]
    exact List.pairwise_map.2 ((pairwise_getRight_of_sublist t (List.Sublist.refl _)).imp
      fun hab => strictMono_restColour hab)
  rw [hs', hlist, List.pairwise_map] at hinc
  obtain ⟨z, hz⟩ := exists_embedSeq_eq (strictMono_restColour (j := (0 : Fin (m + 1)))) s
    (hinc.imp fun hab => strictMono_restColour.lt_iff_lt.1 hab)
  exact ⟨z, by rw [hs', hz]⟩

end Colours

/-- Moving a commuting factor between two copies of the other. -/
theorem mul_mul_mul_eq_of_comm {R : Type*} [Semiring R] (q E F : R) (h : E * F = F * E) :
    q * E * F * E = q * E * (E * F) := by
  rw [h, mul_assoc]

/-- A map into an algebra of a block, read at an equal content. -/
theorem exists_ringHom_cast {I : Type u} {k : Type v} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ} {ls : Fin n → I → ℕ} {ν ν' : Multiset I}
    (h : ν = ν') {B : Type*} [Ring B] (f : B →ₙ+* TensorProductAlgebra Q ls ν) :
    ∃ f' : B →ₙ+* TensorProductAlgebra Q ls ν',
      ∀ b, f' b = (h ▸ f b : TensorProductAlgebra Q ls ν') := by
  subst h
  exact ⟨f, fun _ => rfl⟩

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {w : List I} {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ} {τ : Equiv.Perm (Fin (m + 2 + 2))}

omit [Fintype I] [NeZero D] in
/-- What is killed in the box is a right ideal, on the colours of the longer row. -/
theorem mul_mem_map_boxKilledColours {g : I →₀ ℕ}
    (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
    (hQ : IsParameterPolynomials C Q) :
    ∀ x ∈ (boxKilledColours hQ.toOther lam 0 g (boxSubmodule C Q D w lam hg hQ)).map
        (embedIso hQ.toOther g (redValue_boxColour 0 lam)).toLinearMap,
      ∀ r, x * r ∈ (boxKilledColours hQ.toOther lam 0 g (boxSubmodule C Q D w lam hg hQ)).map
        (embedIso hQ.toOther g (redValue_boxColour 0 lam)).toLinearMap := by
  rintro _ ⟨x, hx, rfl⟩ r
  obtain ⟨r, rfl⟩ := (embedIso hQ.toOther g (redValue_boxColour 0 lam)).surjective r
  exact ⟨x * r, mul_mem_boxKilledColours hx r,
    map_mul (embedIso hQ.toOther g (redValue_boxColour 0 lam)) x r⟩

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- What is killed in the right part is a right ideal. -/
theorem mul_mem_frontPairKilled {g' μ : I →₀ ℕ} {e : I ⊕ ℕ →₀ ℕ} {j : Fin (m + 2 + 1)}
    {hQ : IsParameterPolynomials C Q}
    {he : embedContent (boxColour j) g' 2 + e =
      embedContent (restColour (0 : Fin (m + 2 + 1))) μ (m + 2)} :
    ∀ y ∈ frontPairKilled lam μ hQ he, ∀ b, y * b ∈ frontPairKilled lam μ hQ he := by
  intro y hy b
  obtain ⟨x, hx, e'⟩ := hy
  set ρ := embedIso hQ.toOther μ (redValue_restColour (0 : Fin (m + 2 + 1)) lam)
  obtain ⟨b', hb'⟩ := ρ.surjective (Canon.KLR.weightCast _ he b)
  refine ⟨x * b', by simpa using mul_mul_mem_restKilled hx 1 b', ?_⟩
  show ρ (x * b') = ρ _ * Canon.KLR.weightCast _ he (y * b)
  rw [map_mul, map_mul, hb', ← mul_assoc]
  exact congrArg (· * _) e'

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- The cut column is idempotent. -/
theorem blockColumn_mul_self {k' : Type v} [Field k'] {J : Type u} {D' : Canon.CartanDatum J}
    {P : Canon.KLRParameters D' k'} {ν₁ ν₂ μ : J →₀ ℕ} (v : Canon.KLR.Seq (ν₁ + μ))
    {u : Canon.KLR.KLRAlgebra P ν₂} (hu : u * u = u) :
    blockColumn P ν₁ ν₂ v u * blockColumn P ν₁ ν₂ v u = blockColumn P ν₁ ν₂ v u := by
  rw [blockColumn, mul_assoc, ← mul_assoc (frontLift _ _ _ _ _), frontLift_mul_frontColumn,
    mul_assoc, ← frontLift_mul, hu, ← mul_assoc, frontColumn_mul_self]

variable (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
  (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
include hτb hτb' hτr in
/-- The row beside the first pair is the row below without the pair that came in its place. -/
theorem restRow_eq :
    lam ∘ gapSkip (0 : Fin (m + 2 + 1)) = (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m) := funext fun c => by
  refine congrArg lam (eq_comm.1 ?_)
  rcases lt_or_ge (c : ℕ) 2 with h | h
  · rcases (show (c : ℕ) = 0 ∨ (c : ℕ) = 1 by omega) with h | h
    · rw [show gapSkip (pairPlace m) c = (0 : Fin (m + 2 + 2)) from
        Fin.ext (by simp [gapSkip_val, h]), hτb]
      exact Fin.ext (by simp [gapSkip_val, h])
    · rw [show gapSkip (pairPlace m) c = (1 : Fin (m + 2 + 2)) from
        Fin.ext (by simp [gapSkip_val, h]), hτb']
      exact Fin.ext (by simp [gapSkip_val, h])
  · have he : gapSkip (pairPlace m) c = gapSkip (0 : Fin (m + 2 + 1)) c :=
      Fin.ext (by simp [gapSkip_val, h.not_gt])
    rw [he, hτr, he]

include hτr in
omit [Fintype I] in
/-- A diagram of the pair acts on a right part through its value. -/
theorem rightPairValue_mul_frontPair (hQ : IsParameterPolynomials C Q) {νr : Multiset I}
    {μr g₂ : I →₀ ℕ} (hr : Finsupp.toMultiset μr = νr)
    (hg₂ : Finsupp.toMultiset g₂ = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
    (t : StendhalTriple (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) ∘ gapSkip (0 : Fin (m + 1))) νr)
    (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr))
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2))
    (hd : frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' * d *
      frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d) :
    rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ hr hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂) t
        (z * Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (d ⊗ₜ 1)) =
      (show (Block C Q w (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) (0 : Fin (m + 1)).castSucc)
          (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) (0 : Fin (m + 1)).succ))ᵐᵒᵖ from
        op (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d)) •
        rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ hr hg₂
          (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂) t z := by
  let f := embedIso hQ.toOther g₂ (redValue_restPair (j := pairPlace m)
    (restRow_eq (lam := lam) hτb hτb' hτr) rfl)
  obtain ⟨a, rfl⟩ := f.surjective d
  refine (rightPairValue_mul_juxtapose (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ hr
    hg₂ (restRow_eq hτb hτb' hτr) rfl
    (pairsRest_right μr g₂) t z (a := a) (f.injective ?_)).trans ?_
  · rw [map_mul, map_mul]
    exact hd
  · refine congrArg (fun b => op b • _) ?_
    exact (congrArg (boxBlockClass C Q w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hg₂ hQ)
      (f.symm_apply_apply a)).symm

/-- Scalars commute with the action below. -/
theorem smulCommClass_crossedCup (ν : Multiset I) :
    SMulCommClass (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0))ᵐᵒᵖ k
      (crossedCup C Q D w lam ν τ).carrier :=
  ⟨fun a c x => by
    show a • (algebraMap k (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        (ν + capContent C w lam 0))ᵐᵒᵖ c) • x =
      (algebraMap k (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        (ν + capContent C w lam 0))ᵐᵒᵖ c) • a • x
    rw [smul_smul, smul_smul, Algebra.commutes]⟩

section Placed

variable {ν ν' : Multiset I} {μr g g₂ : I →₀ ℕ}

variable (C Q D w) in
/-- What the cup kills in its box, on the colours of the longer row. -/
abbrev cupBoxKilled (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
    (hQ : IsParameterPolynomials C Q) :
    Submodule k (Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)) :=
  (boxKilledColours hQ.toOther lam 0 g (boxSubmodule C Q D w lam hg hQ)).map
    (embedIso hQ.toOther g (redValue_boxColour 0 lam)).toLinearMap

/-- The colours below an arrangement with the box of the second pair in front, without that box. -/
def pairColumnSeq (tr : Triple (μr + g) (m + 2)) :
    Canon.KLR.Seq (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + pairsRest m μr) :=
  ⟨(embedSeq (restColour (pairPlace m)) (μr + g) tr).1,
    (embedSeq (restColour (pairPlace m)) (μr + g) tr).2.trans
      (congrArg _ (pairsRest_left μr g).symm)⟩

/-- The arrangement beside both pairs of a shuffle. -/
def restArrangement (L : Fin (m + 2) → I → ℕ) (tr : Triple (μr + g) (m + 2))
    (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
      (pairColumnSeq tr)) :
    StendhalTriple (L ∘ gapSkip (0 : Fin (m + 1))) (Finsupp.toMultiset μr) :=
  (tripleEquiv (lam := L ∘ gapSkip (0 : Fin (m + 1))) rfl).symm
    (exists_restTriple (v := pairColumnSeq tr) rfl f).choose

omit [Fintype I] in
/-- Its colours are those that the shuffle sends to the right. -/
theorem val_rightSeq_restArrangement (L : Fin (m + 2) → I → ℕ) (tr : Triple (μr + g) (m + 2))
    (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
      (pairColumnSeq tr)) :
    f.rightSeq.1 = ((embedSeq (restColour (0 : Fin (m + 1))) μr
      ((restArrangement L tr f).toTriple rfl)).1).map
        (strandColour I (restColour (0 : Fin (m + 2 + 1)))) := by
  rw [restArrangement, show ((tripleEquiv (lam := L ∘ gapSkip (0 : Fin (m + 1))) rfl).symm
      (exists_restTriple (v := pairColumnSeq tr) rfl f).choose).toTriple rfl = _ from
    (tripleEquiv (lam := L ∘ gapSkip (0 : Fin (m + 1))) rfl).apply_symm_apply _]
  exact (exists_restTriple (v := pairColumnSeq tr) rfl f).choose_spec

variable (C Q w lam τ) in
/-- The right part of a shuffle: what ends in the box of the pair in front of the arrangement. -/
abbrev PairRightPart (tr : Triple (μr + g) (m + 2))
    (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
      (pairColumnSeq tr)) : Type max u v :=
  BoxRightPart C Q w (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f)

variable (tr : Triple (μr + g) (m + 2))
  (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
    (pairColumnSeq tr))

/-- The box of the second pair is that of the row without the pair. -/
@[instance_reducible]
def pairRightModule : Module (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
    ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ))ᵐᵒᵖ (PairRightPart C Q w lam τ tr f) :=
  (inferInstance : Module (Block C Q w (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m))
      (0 : Fin (m + 1)).castSucc) (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m))
        (0 : Fin (m + 1)).succ))ᵐᵒᵖ (PairRightPart C Q w lam τ tr f))

attribute [local instance] pairRightModule

omit [Fintype I] in
/-- Scalars commute with it. -/
theorem smulCommClass_pairRightPart : SMulCommClass k
    (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
      ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ))ᵐᵒᵖ (PairRightPart C Q w lam τ tr f) :=
  (inferInstance : SMulCommClass k (Block C Q w (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m))
      (0 : Fin (m + 1)).castSucc) (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m))
        (0 : Fin (m + 1)).succ))ᵐᵒᵖ (PairRightPart C Q w lam τ tr f))

attribute [local instance] smulCommClass_pairRightPart

variable (hQ : IsParameterPolynomials C Q) (hν : Finsupp.toMultiset (μr + g₂) = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
  (φ : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
      ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+*
    TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1))))

attribute [local instance] smulCommClass_crossedCup

/-- Scalars commute with the action below, the other way round. -/
theorem smulCommClass_crossedCup' :
    SMulCommClass k (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0))ᵐᵒᵖ
      (crossedCup C Q D w lam ν τ).carrier :=
  have : SMulCommClass (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0))ᵐᵒᵖ k
      (crossedCup C Q D w lam ν τ).carrier := smulCommClass_crossedCup ν
  SMulCommClass.symm (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0))ᵐᵒᵖ k _

attribute [local instance] smulCommClass_crossedCup'

/-- The element of a diagram in the part at the arrangement. -/
def crossedPartClass : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
    (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 +
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr)) →ₗ[k]
    restrictedPart (NonUnitalRingHom.op φ) (crossedCup C Q D w lam ν τ).carrier where
  toFun q := ⟨op (φ 1) • frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂) q,
    map_smul_mem_restrictedPart (φ := NonUnitalRingHom.op φ) 1 _⟩
  map_add' a b := Subtype.ext (by
    show op (φ 1) • frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂) (a + b) = _
    rw [map_add]
    exact smul_add _ _ _)
  map_smul' c a := Subtype.ext (by
    show op (φ 1) • frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂) (c • a) = _
    rw [map_smul]
    exact smul_comm (op (φ 1)) c _)

variable (hν' : Finsupp.toMultiset (μr + g) = ν')
  (hg₂ : Finsupp.toMultiset g₂ = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
  (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
    ν + capContent C w lam (0 : Fin (m + 2 + 1)))
  (hφ : ∀ b, φ b = (hN ▸ placedBox C Q w (lam ∘ ⇑τ⁻¹)
      ((tripleEquiv (lam := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hν').symm tr) b :
    TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1)))))

include hτb hτb' hτr hν' hg₂ hφ in
/-- Above the column the element is the one in the product. -/
theorem val_crossedPartClass_mul_blockColumn (q : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
    (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 +
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr))) :
    (crossedPartClass (D := D) (lam := lam) (τ := τ) hQ hν hg φ (q *
      blockColumn (extParams hQ.toOther lam) _ _ (pairColumnSeq tr)
        (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb'))).1 =
      frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂) (q *
        blockColumn (extParams hQ.toOther lam) _ _ (pairColumnSeq tr)
          (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) := by
  show op (φ 1) • _ = _
  rw [hφ, op_placedBox_one_smul_frontPairClass (D := D) hν hg hQ hg₂ (pairsRest_right μr g₂)
    hτb hτb' hτr (pairColumnSeq tr) tr rfl hN hν', mul_assoc,
    blockColumn_mul_self (pairColumnSeq tr) (frontPairUnit_mul_self hQ hτb hτb')]

include hτb hτb' hτr hν' hg₂ hφ in
/-- A diagram of the pair below acts through its value. -/
theorem crossedPartClass_mul_frontLift (r : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) _)
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2))
    (hd : frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' * d *
      frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d) :
    crossedPartClass (D := D) (lam := lam) (τ := τ) hQ hν hg φ (Canon.KLR.concatUnit _ _ _ * r *
        blockColumn (extParams hQ.toOther lam) _ _ (pairColumnSeq tr)
          (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb') *
        frontLift (extParams hQ.toOther lam) _ _ _ d) =
      op (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d) •
        crossedPartClass (D := D) (lam := lam) (τ := τ) hQ hν hg φ
          (Canon.KLR.concatUnit _ _ _ * r * blockColumn (extParams hQ.toOther lam) _ _
            (pairColumnSeq tr) (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) := by
  obtain ⟨hud, hdu⟩ := And.intro
    (show frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' * d = d by
      conv_lhs => rw [← hd, ← mul_assoc, ← mul_assoc, frontPairUnit_mul_self]
      exact hd)
    (show d * frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d by
      conv_lhs => rw [← hd, mul_assoc, frontPairUnit_mul_self]
      exact hd)
  set E := blockColumn (extParams hQ.toOther lam) _ _ (pairColumnSeq tr)
    (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')
  set q := Canon.KLR.concatUnit _ _ _ * r
  have h : op (φ 1) • frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂)
        (q * E * frontLift (extParams hQ.toOther lam) _ _ _ d) =
      op (φ (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d)) •
        frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂) (q * E) := by
    rw [hφ, hφ, op_placedBox_one_smul_frontPairClass (D := D) hν hg hQ hg₂ (pairsRest_right μr g₂)
      hτb hτb' hτr (pairColumnSeq tr) tr rfl hN hν',
      op_placedBox_smul_frontPairClass (D := D) hν hg hQ hg₂ (pairsRest_right μr g₂) hτb hτb' hτr
        (pairColumnSeq tr) tr rfl hN hν' _ d hd]
    exact congrArg (frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂))
      (mul_mul_mul_eq_of_comm q _ _ (blockColumn_mul_frontLift (pairColumnSeq tr) hud hdu))
  exact Subtype.ext (h.trans (congrArg
    (op (φ (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d)) • ·)
    (val_crossedPartClass_mul_blockColumn hτb hτb' hτr tr hQ hν hg φ hν' hg₂ hN hφ q).symm))

variable (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
  (hmod : HasCapModules C Q D w lam 0 ν)

include hbox hrest hmod hφ in
/-- **The part at one arrangement**: over the shuffles of the colours beside the box, what is left
of the box of the cup times what ends in the box of the pair. -/
theorem exists_crossedPartEquiv :
    ∃ Φ : (∀ f, PairRightPart C Q w lam τ tr f ⊗[k]
        leftQuotient (extParams hQ.toOther lam) (cupBoxKilled C Q D w hg hQ) f) ≃ₗ[
          (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
            ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ))ᵐᵒᵖ]
        restrictedPart (NonUnitalRingHom.op φ) (crossedCup C Q D w lam ν τ).carrier,
      ∀ c, Φ (fun f => TensorProduct.comm k _ _ (TensorProduct.map
          ((cupBoxKilled C Q D w hg hQ).mkQ ∘ₗ LinearMap.mulRight k
            (Canon.KLR.e _ f.leftSeq)).rangeRestrict
          (rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl
            hg₂ (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
            (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f)) (c f))) =
        crossedPartClass (D := D) (lam := lam) (τ := τ) hQ hν hg φ
          (rotatedSum (pairColumnSeq tr) c * frontLift (extParams hQ.toOther lam) _ _ _
            (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) :=
  exists_rotatedEquiv (mul_mem_map_boxKilledColours (D := D) hg hQ)
    (Y := frontPairKilled lam (μr + g₂) hQ (pairsRest_right μr g₂)) mul_mem_frontPairKilled
    (fun u i hi hu r => mul_e_mem_boxKilledColours_of_head (D := D) hg hQ u i le_rfl hi hu r)
    (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb') (frontPairUnit_mul_self hQ hτb hτb')
    (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb')
    (exists_frontPairValue_eq hQ hg₂ hτb hτb')
    (fun f => rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl
      hg₂ (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
      (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f))
    (fun f => rightPairValue_surjective (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl
      hg₂ _ _ _)
    (fun f z => rightPairValue_eq_zero_iff (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl
      hg₂ (restRow_eq hτb hτb' hτr) rfl
      (pairsRest_right μr g₂) _ f.rightSeq (val_rightSeq_restArrangement _ tr f) z)
    (fun f z d hd => rightPairValue_mul_frontPair hτb hτb' hτr hQ rfl hg₂ _ z d hd)
    (crossedPartClass (D := D) (lam := lam) (τ := τ) hQ hν hg φ)
    (fun x => by
      obtain ⟨r, hr'⟩ := exists_frontPairClass_eq (D := D) hν hg hQ hg₂ (pairsRest_right μr g₂)
        hτb hτb' hτr (pairColumnSeq tr) tr rfl hN hν' hmod x.1 (by rw [← hφ]; exact x.2)
      exact ⟨r, Subtype.ext ((val_crossedPartClass_mul_blockColumn hτb hτb' hτr tr hQ hν hg φ hν'
        hg₂ hN hφ _).trans hr')⟩)
    (fun r => by
      refine (Subtype.ext_iff.trans ?_).trans (frontPairClass_eq_zero_iff (D := D) hν hg hQ hg₂
        (pairsRest_right μr g₂) hτb hτb' hτr (pairColumnSeq tr) tr rfl hN hν' hmod hbox hrest r)
      rw [val_crossedPartClass_mul_blockColumn hτb hτb' hτr tr hQ hν hg φ hν' hg₂ hN hφ]
      rfl)
    (crossedPartClass_mul_frontLift hτb hτb' hτr tr hQ hν hg φ hν' hg₂ hN hφ)

include hτb hτb' hτr hbox hrest hmod hν' hg₂ hφ hν hg hQ in
/-- **At one arrangement the module below the crossings is projective over the box.** -/
theorem projective_crossedPart :
    Module.Projective (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ))ᵐᵒᵖ
      (restrictedPart (NonUnitalRingHom.op φ) (crossedCup C Q D w lam ν τ).carrier) := by
  obtain ⟨Φ, -⟩ := exists_crossedPartEquiv hτb hτb' hτr tr hQ hν hg φ hν' hg₂ hN hφ hbox hrest hmod
  let A := Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
    ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)
  let L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)
  have : ∀ f, IsScalarTower k Aᵐᵒᵖ (PairRightPart C Q w lam τ tr f) := fun f =>
    isScalarTower_boxRightPart (C := C) (Q := Q) (w := w) (restArrangement L tr f)
  have : ∀ f, Module.Projective Aᵐᵒᵖ (PairRightPart C Q w lam τ tr f) := fun f =>
    projective_restrictedPart_op_placedBox (C := C) (Q := Q) (w := w) (restArrangement L tr f)
  have : Module.Projective Aᵐᵒᵖ (∀ f, PairRightPart C Q w lam τ tr f ⊗[k]
      leftQuotient (extParams hQ.toOther lam) (cupBoxKilled C Q D w hg hQ) f) :=
    Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := Aᵐᵒᵖ)
      (M := fun f => PairRightPart C Q w lam τ tr f ⊗[k]
        leftQuotient (extParams hQ.toOther lam) (cupBoxKilled C Q D w hg hQ) f))
  exact Module.Projective.of_equiv Φ

end Placed

end FloerLinks.Webster.CupFirst

end
