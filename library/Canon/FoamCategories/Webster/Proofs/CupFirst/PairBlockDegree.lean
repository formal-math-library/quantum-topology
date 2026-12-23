/-
The degree of a crossed pair placed in front of the other strands.
-/
import Canon.FoamCategories.Webster.Braiding
import Canon.FoamCategories.Webster.Proofs.CupFirst.PairBlock
import Canon.FoamCategories.Webster.Proofs.CupFirst.PairBlockValue
import Canon.FoamCategories.Webster.Proofs.RedKLR.Bijective
import Canon.FoamCategories.Webster.Proofs.RedStrip.CrossingGenerators
import Canon.Other.Proofs.DiagramAlgebra.KLR.ConcatGrading
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.GradedMaps

/-!
# A crossed pair placed in front keeps its degree

A diagram of the box beside all arrangements of the other strands has the degree of the diagram
of the box, and diagrams between the two orders of the box go to diagrams between the two orders
of the row. So a homogeneous element of the bimodule of the crossed pair is, placed in front, one
of the bimodule of the row in the same degree.

## Main statements

* `FloerLinks.Webster.CupFirst.boxRowHom_mem_degreePiece`: placing the box in front keeps
  degrees.
* `FloerLinks.Webster.CupFirst.redQuotientMap_boxRowHom_mem_sandwich`: and crossings.
* `FloerLinks.Webster.CupFirst.exists_mem_deg_braidingValue_eq_pairBlock`: the homogeneous
  elements.
-/

noncomputable section

universe u v

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.CupFirst

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redUnit redContent redValue extParams
  toSeq_mul_redUnit)
open FloerLinks.Webster.Stendhal (boxLabels insertBox)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedStrip (blockMap colourValue)
open FoamCat.Webster (gapSkip crossingPerm)
open KLRAlgebra (lo)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

section Algebra

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k}

/-- Equal contents have the same pieces. -/
theorem weightCast_mem_degreePiece {J : Type u} {D' : Canon.CartanDatum J}
    {P' : Canon.KLRParameters D' k} {ν ν' : J →₀ ℕ} (h : ν = ν') {n : ℤ}
    {r : Canon.KLR.KLRAlgebra P' ν} (hr : r ∈ Canon.KLR.degreePiece P' ν n) :
    Canon.KLR.weightCast P' h r ∈ Canon.KLR.degreePiece P' ν' n := by
  subst h
  exact hr

/-- The pairing of the colours is that of the renamed ones. -/
theorem dot_strandColour {n m : ℕ} {lam : Fin n → I → ℕ} {Lam : Fin m → I → ℕ} {f : ℕ ↪ ℕ}
    (hf : ∀ c, redValue lam c = redValue Lam (f c)) (a b : I ⊕ ℕ) :
    (Canon.Stendhal.redDatum D (redValue Lam)).dot (strandColour I f a) (strandColour I f b) =
      (Canon.Stendhal.redDatum D (redValue lam)).dot a b := by
  rcases a with i | c <;> rcases b with i' | c' <;>
    simp [Canon.CartanDatum.dot, Canon.Stendhal.redDatum, hf, f.injective.eq_iff]

/-- The algebra of a row sits inside that of a longer one degree by degree. -/
theorem embedIso_mem_degreePiece {n m : ℕ} {lam : Fin n → I → ℕ} {Lam : Fin m → I → ℕ}
    {f : ℕ ↪ ℕ} {μ : I →₀ ℕ} (hf : ∀ c, redValue lam c = redValue Lam (f c)) {z : ℤ}
    {r : RedAlgebra P lam μ}
    (hr : r ∈ Canon.KLR.degreePiece (extParams P lam) (redContent μ n) z) :
    embedIso P μ hf r ∈ Canon.KLR.degreePiece (extParams P Lam) (embedContent f μ n) z := by
  refine Canon.KLR.apply_mem_of_mem_degreePiece (embedIso P μ hf).toAlgHom _ (fun s => ?_)
    (fun a s => ?_) (fun a s => ?_) hr
  · show embedIso P μ hf _ ∈ _
    rw [embedIso_e]
    exact Canon.KLR.e_mem_degreePiece _ _
  · show embedIso P μ hf _ ∈ _
    rw [map_mul, embedIso_x, embedIso_e,
      show Canon.KLR.dotDegree (Canon.Stendhal.redDatum D (redValue lam)) s.1 a =
        Canon.KLR.dotDegree (Canon.Stendhal.redDatum D (redValue Lam))
          (Canon.KLR.seqEquiv (strandColour I f) rfl s).1 a by
        rcases h : s.1[a]? with _ | (c | c) <;>
          simp [Canon.KLR.dotDegree, Canon.KLR.seqEquiv_val, h, Canon.Stendhal.redDatum]]
    exact Canon.KLR.x_mul_e_mem_degreePiece _ a _
  · show embedIso P μ hf _ ∈ _
    rw [map_mul, embedIso_tau, embedIso_e,
      show Canon.KLR.crossingDegree (Canon.Stendhal.redDatum D (redValue lam)) s.1 a =
        Canon.KLR.crossingDegree (Canon.Stendhal.redDatum D (redValue Lam))
          (Canon.KLR.seqEquiv (strandColour I f) rfl s).1 a by
        rcases h : s.1[a]? with _ | c <;> rcases h' : s.1[a + 1]? with _ | c' <;>
          simp [Canon.KLR.crossingDegree, Canon.KLR.seqEquiv_val, h, h', dot_strandColour hf]]
    exact Canon.KLR.tau_mul_e_mem_degreePiece _ a _

variable {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ}

/-- **A diagram of the box in front keeps its degree.** -/
theorem boxRowHom_mem_degreePiece {z : ℤ}
    {r : RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g}
    (hr : r ∈ Canon.KLR.degreePiece (extParams P (boxLabels Lam (0 : Fin (l + 1))))
      (redContent g 2) z) :
    boxRowHom P Lam μ g r ∈
      Canon.KLR.degreePiece (extParams P Lam) (redContent (μ + g) (l + 2)) z := by
  rw [boxRowHom_apply, boxJoin_tmul]
  refine weightCast_mem_degreePiece _ ?_
  rw [← add_zero z]
  refine Canon.KLR.juxtapose_mem_degreePiece _ _ _ (embedIso_mem_degreePiece _ hr) ?_
  exact embedIso_mem_degreePiece _ (sum_mem fun s _ => Canon.KLR.e_mem_degreePiece _ _)

/-- Diagrams of the box that agree modulo red dots agree in front. -/
theorem redQuotientMap_boxRowHom_congr {a b : RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g}
    (h : redQuotientMap P (boxLabels Lam (0 : Fin (l + 1))) g a =
      redQuotientMap P (boxLabels Lam (0 : Fin (l + 1))) g b) :
    redQuotientMap P Lam (μ + g) (boxRowHom P Lam μ g a) =
      redQuotientMap P Lam (μ + g) (boxRowHom P Lam μ g b) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, boxRowHom_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (boxJoin_mem_redIdeal (Or.inl
    (Ideal.Quotient.eq.1 h)))

variable {i : Fin (l + 2 - 1)}

/-- The crossing of the row exchanges the ends of the box. -/
theorem crossingPerm_castLE (hi : (i : ℕ) = 0) (c : Fin 2) :
    crossingPerm i (Fin.castLE (Nat.le_add_left 2 l) c) =
      Fin.castLE (Nat.le_add_left 2 l) (crossingPerm (0 : Fin (2 - 1)) c) := by
  have hlo : lo i = Fin.castLE (Nat.le_add_left 2 l) 0 := Fin.ext hi
  have hhi : KLRAlgebra.hi i = Fin.castLE (Nat.le_add_left 2 l) 1 :=
    Fin.ext (show (i : ℕ) + 1 = 1 by omega)
  fin_cases c
  · show Equiv.swap (lo i) (KLRAlgebra.hi i) (Fin.castLE _ 0) = Fin.castLE _ 1
    rw [← hlo, Equiv.swap_apply_left, hhi]
  · show Equiv.swap (lo i) (KLRAlgebra.hi i) (Fin.castLE _ 1) = Fin.castLE _ 0
    rw [← hhi, Equiv.swap_apply_right, hlo]

/-- The crossing of the row leaves the other strands in their places. -/
theorem crossingPerm_of_two_le (hi : (i : ℕ) = 0) (m : Fin (l + 2)) (hm : 2 ≤ (m : ℕ)) :
    crossingPerm i m = m :=
  Equiv.swap_apply_of_ne_of_ne
    (fun e => by have e' : (m : ℕ) = (i : ℕ) := congrArg Fin.val e; omega)
    fun e => by have e' : (m : ℕ) = (i : ℕ) + 1 := congrArg Fin.val e; omega

/-- The exchanged triples of the box, in front, are exchanged triples of the row. -/
theorem boxJoin_e_orderSeq (hi : (i : ℕ) = 0) (w : Triple μ l) (z : Triple g 2) :
    boxJoin 0 Lam P μ g
        (Canon.KLR.e _ (orderSeq g (crossingPerm (0 : Fin (2 - 1))) z) ⊗ₜ
          Canon.KLR.e _ w.toSeq) =
      Canon.KLR.e (extParams P Lam) (orderSeq (μ + g) (crossingPerm i) (insertBox w 0 z)) := by
  rw [boxJoin_tmul, embedIso_e, embedIso_e, Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e]
  refine congrArg _ (Canon.KLR.Seq.ext ?_)
  rw [orderSeq_val]
  refine Eq.trans ?_ (congrArg (List.map _)
    (toSeq_insertBox (j := (0 : Fin (l + 1))) rfl w z)).symm
  rw [List.map_append, embedSeq_val, embedSeq_val, List.map_map, List.map_map]
  show (orderSeq g _ z).1.map _ ++ w.toSeq.1.map _ = _
  rw [orderSeq_val, List.map_map]
  exact congrArg₂ (· ++ ·)
    (List.map_congr_left fun c _ => (orderColour_boxColour (crossingPerm_castLE hi) c).symm)
    (List.map_congr_left fun c _ => (orderColour_restColour (crossingPerm_of_two_le hi) c).symm)

/-- An exchanged triple absorbs the sum of all. -/
theorem e_orderSeq_mul_sum {n : ℕ} {lam : Fin n → I → ℕ} (σ : Equiv.Perm (Fin n))
    (z : Triple μ n) :
    Canon.KLR.e (extParams P lam) (orderSeq μ σ z) *
        ∑ t : Triple μ n, Canon.KLR.e (extParams P lam) (orderSeq μ σ t) =
      Canon.KLR.e (extParams P lam) (orderSeq μ σ z) := by
  have h : ∀ t : Triple μ n, Canon.KLR.e (extParams P lam) (orderSeq μ σ t) =
      orderIso P lam μ σ (Canon.KLR.e _ t.toSeq) := fun t => (orderIso_e P lam μ σ t.toSeq).symm
  simp only [h]
  rw [← map_sum, ← map_mul]
  exact congrArg _ (toSeq_mul_redUnit z)

/-- **Diagrams between the two orders of the box are, in front, ones between the two orders of
the row.** -/
theorem redQuotientMap_boxRowHom_mem_sandwich (hi : (i : ℕ) = 0)
    {r : RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g}
    (hr : redQuotientMap P (boxLabels Lam (0 : Fin (l + 1))) g r ∈ sandwich k
      (redQuotientMap P (boxLabels Lam (0 : Fin (l + 1))) g
        (redUnit P (boxLabels Lam (0 : Fin (l + 1))) g))
      (orderUnit P (boxLabels Lam (0 : Fin (l + 1))) g (crossingPerm (0 : Fin (2 - 1))))) :
    redQuotientMap P Lam (μ + g) (boxRowHom P Lam μ g r) ∈ sandwich k
      (redQuotientMap P Lam (μ + g) (redUnit P Lam (μ + g)))
      (orderUnit P Lam (μ + g) (crossingPerm i)) := by
  constructor
  · have h : redQuotientMap P (boxLabels Lam (0 : Fin (l + 1))) g
        (redUnit P (boxLabels Lam (0 : Fin (l + 1))) g * r) =
          redQuotientMap P (boxLabels Lam (0 : Fin (l + 1))) g r := (map_mul _ _ _).trans hr.1
    rw [← redQuotientMap_boxRowHom_congr h, map_mul (boxRowHom P Lam μ g), ← map_mul, ← mul_assoc,
      show redUnit P Lam (μ + g) * boxRowHom P Lam μ g (redUnit P _ g) =
          boxRowHom P Lam μ g (redUnit P _ g) from
        (redUnit_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl).1]
  · set S := ∑ t : Triple g 2, Canon.KLR.e (extParams P (boxLabels Lam (0 : Fin (l + 1))))
      (orderSeq g (crossingPerm (0 : Fin (2 - 1))) t) with hS
    have h : redQuotientMap P (boxLabels Lam (0 : Fin (l + 1))) g (r * S) =
        redQuotientMap P (boxLabels Lam (0 : Fin (l + 1))) g r := (map_mul _ _ _).trans hr.2
    rw [← redQuotientMap_boxRowHom_congr h, map_mul (boxRowHom P Lam μ g), orderUnit, ← map_mul,
      mul_assoc]
    refine congrArg (fun q => redQuotientMap P Lam (μ + g) (boxRowHom P Lam μ g r * q)) ?_
    rw [boxRowHom_apply, hS, redUnit, TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [boxJoin_e_orderSeq hi, e_orderSeq_mul_sum]

end Algebra

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {l : ℕ}

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The value of a class of diagrams is the value of the map of the crossing. -/
theorem braidingValue_eq_blockMap_crossingMap (hQ : IsParameterPolynomials C Q) {n : ℕ}
    (lam : Fin n → I → ℕ) {ν : Multiset I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (i : Fin (n - 1)) (h : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin n))⁻¹)
    (v : WStendhalModule k lam (crossingPerm i) ν) :
    RedStrip.braidingValue hQ lam hν 1 (crossingPerm i) h
        (braidingClass Q lam (crossingPerm i) ν v) =
      blockMap hQ.toOther lam μ (crossingMap hQ lam i hν (LocalWQuotient.mk v)).1 :=
  (RedStrip.braidingValue_class hQ lam hν 1 _ h v).trans
    (congrArg _ (quotientVal_eq_crossingMap hQ lam hν i _))

/-- **A homogeneous element of the bimodule of the crossed pair is, placed in front, one of the
row's in the same degree.** -/
theorem exists_mem_deg_braidingValue_eq_pairBlock (hQ : IsParameterPolynomials C Q)
    (Lam : Fin (l + 2) → I → ℕ) (μ g : I →₀ ℕ) {ν g' : Multiset I}
    (hg : Finsupp.toMultiset g = g') (hμg : Finsupp.toMultiset (μ + g) = ν + g')
    {i : Fin (l + 2 - 1)} (hi : (i : ℕ) = 0)
    (h₂ : boxLabels Lam (0 : Fin (l + 1)) =
      boxLabels Lam (0 : Fin (l + 1)) ∘ ⇑(1 : Equiv.Perm (Fin 2))⁻¹)
    (h : Lam = Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) (z : ℤ)
    {b : (crossingBimodule C D Q (boxLabels Lam (0 : Fin (l + 1))) (0 : Fin (2 - 1)) g').carrier}
    (hb : b ∈
      (crossingBimodule C D Q (boxLabels Lam (0 : Fin (l + 1))) (0 : Fin (2 - 1)) g').deg z) :
    ∃ y ∈ (crossingBimodule C D Q Lam i (ν + g')).deg z,
      RedStrip.braidingValue hQ Lam hμg 1 (crossingPerm i) h y =
        pairBlock hQ.toOther Lam μ g (RedStrip.braidingValue hQ (boxLabels Lam (0 : Fin (l + 1)))
          hg 1 (crossingPerm (0 : Fin (2 - 1))) h₂ b) := by
  suffices key : (BraidingBimodule.degreePiece Q (boxLabels Lam (0 : Fin (l + 1)))
      (crossingPerm (0 : Fin (2 - 1))) g'
      (fun x => crossingDegree C D (boxLabels Lam (0 : Fin (l + 1))) 0 x.2.2) z).map
        (pairBlockLinear hQ.toOther Lam μ g ∘ₗ RedStrip.braidingValue hQ
          (boxLabels Lam (0 : Fin (l + 1))) hg 1 (crossingPerm (0 : Fin (2 - 1))) h₂) ≤
      (BraidingBimodule.degreePiece Q Lam (crossingPerm i) (ν + g')
        (fun x => crossingDegree C D Lam i x.2.2) z).map
          (RedStrip.braidingValue hQ Lam hμg 1 (crossingPerm i) h) from key ⟨b, hb, rfl⟩
  refine (Submodule.map_span_le _ _ _).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  set n : ℤ := WStendhalDiagram.pairDegree C (0 : Fin 2 → Fin 2 → ℤ) x.2.2 with hn
  have hxn : crossingDegree C D (boxLabels Lam (0 : Fin (l + 1))) (0 : Fin (2 - 1)) x.2.2 = z :=
    hx
  have hz : z = D * n - redPair C D Lam (lo i) (KLRAlgebra.hi i) := by
    rw [← hxn, crossingDegree_eq, ← hn]
    refine congrArg ((D : ℤ) * n - ·) ?_
    have hlo : lo i = (0 : Fin (l + 1)).castSucc := Fin.ext hi
    have hhi : KLRAlgebra.hi i = (0 : Fin (l + 1)).succ := Fin.ext (by
      show (i : ℕ) + 1 = 0 + 1
      omega)
    rw [hlo, hhi]
    rfl
  obtain ⟨r, hr, hre⟩ : (crossingMap hQ (boxLabels Lam (0 : Fin (l + 1))) (0 : Fin (2 - 1)) hg
      (LocalWQuotient.mk (WStendhalModule.of x))).1 ∈
        redDegreePiece hQ.toOther (boxLabels Lam (0 : Fin (l + 1))) g n :=
    crossingMap_mem_redDegreePiece hQ _ _ hg ⟨_, Submodule.subset_span ⟨x, hn.symm, rfl⟩, rfl⟩
  have hY : redQuotientMap hQ.toOther Lam (μ + g) (boxRowHom hQ.toOther Lam μ g r) ∈
      crossingSpace hQ Lam i (μ + g) ⊓ redDegreePiece hQ.toOther Lam (μ + g) n := by
    refine ⟨redQuotientMap_boxRowHom_mem_sandwich hi ?_, _, boxRowHom_mem_degreePiece hr, rfl⟩
    rw [show redQuotientMap hQ.toOther (boxLabels Lam (0 : Fin (l + 1))) g r = _ from hre]
    exact (crossingMap hQ _ _ hg _).2
  rw [← map_crossingMap_degreePiece_of_crossingDegree hQ hμg D n, ← hz] at hY
  obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := hY
  refine ⟨braidingClass Q Lam (crossingPerm i) (ν + g') v, ?_, ?_⟩
  · show _ ∈ Submodule.span k _
    rw [WStendhalModule.degreePiece] at hv
    have := Submodule.mem_map_of_mem (f := braidingClass Q Lam (crossingPerm i) (ν + g')) hv
    rwa [Submodule.map_span, ← Set.image_comp] at this
  · rw [braidingValue_eq_blockMap_crossingMap]
    refine Eq.trans ?_ (congrArg (pairBlock hQ.toOther Lam μ g)
      (braidingValue_eq_blockMap_crossingMap hQ _ hg _ h₂ (WStendhalModule.of x))).symm
    rw [← hre]
    refine Eq.trans ?_ (pairBlock_colourValue r).symm
    exact congrArg (blockMap hQ.toOther Lam (μ + g)) hv'

end FloerLinks.Webster.CupFirst

end
