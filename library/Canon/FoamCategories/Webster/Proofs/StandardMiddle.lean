/-
The middles of the layers at the last red strand.
-/
import Canon.FoamCategories.Webster.Proofs.StandardCorner
import Canon.FoamCategories.Webster.Proofs.StandardCount
import Canon.FoamCategories.Webster.Proofs.StandardTransfer
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The middles of the layers at the last red strand

The layers of `T^lam` are ranked by the number of black strands right of the last red one. Between
two triples of rank `q` what keeps to the two sides of the cut lies, modulo lower rank, in a graded
space whose dimensions are at most those of the algebras of the two sides.

## Main statements

* `FloerLinks.Webster.exists_leftPart`: the cut of a triple.
* `FloerLinks.Webster.exists_middle`: the middles and their dimensions.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal corner gdim)
open scoped TensorProduct Classical

universe u v

variable {I : Type u}

/-- The black strands behind the last red one, newest first. -/
def tailBlock (w : List (Option I)) : List I :=
  (w.reverse.takeWhile Option.isSome).filterMap id

/-- The strands left of the last red one. -/
def leftPart (w : List (Option I)) : List (Option I) :=
  w.take (w.length - (tailLength w + 1))

/-- The tail of a list with a red strand and only black ones behind it. -/
lemma tailBlock_eq (A : List (Option I)) (S : List I) :
    tailBlock (A ++ none :: S.reverse.map some) = S ∧
      tailLength (A ++ none :: S.reverse.map some) = S.length ∧
        leftPart (A ++ none :: S.reverse.map some) = A := by
  have h : (A ++ none :: S.reverse.map some).reverse.takeWhile Option.isSome = S.map some := by
    rw [List.reverse_append, List.reverse_cons, ← List.map_reverse, List.reverse_reverse,
      List.append_assoc, List.takeWhile_append_of_pos fun x hx => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
        rfl]
    simp
  have hlen : tailLength (A ++ none :: S.reverse.map some) = S.length := by
    rw [tailLength, h, List.length_map]
  refine ⟨?_, hlen, ?_⟩
  · rw [tailBlock, h, List.filterMap_map]
    simp
  rw [leftPart, hlen]
  simp

variable {ν : I →₀ ℕ} {ℓ : ℕ}

/-- The cut of a triple at its last red strand. -/
lemma exists_leftPart (w : Triple ν (ℓ + 1)) :
    w.1 = leftPart w.1 ++ none :: (tailBlock w.1).reverse.map some ∧
      (tailBlock w.1).length = tailLength w.1 ∧ redCount (leftPart w.1) = ℓ ∧
        (leftPart w.1).length + 1 + tailLength w.1 = KLR.size ν + (ℓ + 1) ∧
          tailLength w.1 ≤ KLR.size ν := by
  have hcount := w.redCount_eq
  obtain ⟨A, bs, hw⟩ := QuantumGroup.HighestWeightTensor.exists_eq_append_none (z := w.1)
    (by rw [← redCount_eq_redStrands, hcount]; omega)
  have hw' : w.1 = A ++ none :: bs.reverse.reverse.map some := by simpa using hw
  obtain ⟨h1, h2, h3⟩ := tailBlock_eq A bs.reverse
  rw [← hw'] at h1 h2 h3
  have hred : redCount A = ℓ := by
    rw [hw, redCount_append] at hcount
    have : redCount (bs.map some) = 0 := by
      rw [redCount_eq_redStrands, QuantumGroup.HighestWeightTensor.redStrands, List.countP_map]
      simp
    simp only [redCount, this] at hcount
    omega
  have hlen := w.length_eq
  rw [hw] at hlen
  simp only [List.length_append, List.length_cons, List.length_map] at hlen
  have hA : ℓ ≤ A.length := by
    rw [← hred, redCount_eq_redStrands, QuantumGroup.HighestWeightTensor.redStrands]
    exact List.countP_le_length
  rw [h1, h2, h3, List.length_reverse]
  exact ⟨hw', rfl, hred, by omega, by omega⟩

variable {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin (ℓ + 1) → I → ℕ)

/-- A row has rank `q` exactly when it is cut `q` strands left of its right end. -/
lemma isCut_iff {w : Triple ν (ℓ + 1)} {r : ℕ} (hr : r < KLR.size ν + (ℓ + 1)) :
    (stendhalCutSetting P lam ν).IsCut w (KLR.size ν + (ℓ + 1)) r ↔
      r + 1 + tailLength w.1 = KLR.size ν + (ℓ + 1) := by
  obtain ⟨hw, hlen, -, hN, -⟩ := exists_leftPart w
  obtain ⟨A, hA⟩ : ∃ A, leftPart w.1 = A := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, tailBlock w.1 = S := ⟨_, rfl⟩
  rw [hA, hS] at hw
  rw [hA] at hN
  have hat : w.1[A.length]? = some none := by simp [hw]
  have hafter : ∀ i, A.length < i → w.1[i]? ≠ some none := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = A.length + (j + 1) := ⟨i - A.length - 1, by omega⟩
    rw [hw, List.getElem?_append_right (by omega)]
    simp [-List.map_reverse, List.getElem?_map]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy r A.length with h | h | h
    · exact absurd hat (h2 _ h (by omega))
    · omega
    · exact absurd h1 (hafter r h)
  · intro h
    obtain rfl : r = A.length := by omega
    exact ⟨hat, fun i hi _ => hafter i hi⟩

/-- The ideal of the triples of rank less than `q`. -/
abbrev layerIdeal (q : ℕ) : Ideal (TensorProductAlgebra P lam ν) :=
  Ranked.rankIdeal (fun w : Triple ν (ℓ + 1) => TensorProductAlgebra.e P lam w)
    (fun w => tailLength w.1) (KLR.size ν + 1) q

/-- The ideal of lower rank as a space. -/
abbrev layerSpace (q : ℕ) : Submodule k (TensorProductAlgebra P lam ν) :=
  (layerIdeal P lam q).restrictScalars k

/-- The vertical strands are orthogonal idempotents. -/
lemma orthogonalIdempotents_e :
    OrthogonalIdempotents fun w : Triple ν (ℓ + 1) => TensorProductAlgebra.e P lam w where
  idem w := TensorProductAlgebra.e_mul_self P lam w
  ortho w z h := by
    show ofStendhal P lam ν _ * ofStendhal P lam ν _ = 0
    rw [← map_mul, StendhalAlgebra.e_mul_of_ne P lam h, map_zero]

/-- An idempotent of lower rank lies in the ideal. -/
lemma e_mem_layerIdeal {w : Triple ν (ℓ + 1)} {q : ℕ} (h : tailLength w.1 < q) :
    TensorProductAlgebra.e P lam w ∈ layerIdeal P lam q :=
  StandardStratification.chainIdeal_mono _ (Nat.succ_le_of_lt h)
    (Ranked.idem_mem_rankIdeal (orthogonalIdempotents_e P lam) rfl
      (Nat.lt_succ_of_le (exists_leftPart w).2.2.2.2))

variable {P lam}

/-- What the quotient map kills on the right side goes to lower rank. -/
lemma ofStendhal_right_mem {ν₁ ν₂ : I →₀ ℕ}
    {y : StendhalAlgebra P (fun b => lam (Fin.natAdd ℓ b)) ν₂}
    (hy : ofStendhal P (fun b => lam (Fin.natAdd ℓ b)) ν₂ y = 0) :
    ofStendhal P lam (ν₁ + ν₂) ((Placement.right ν₁ ν₂ lam).hom P y) ∈
      layerIdeal P lam (KLR.size ν₂) := by
  set J := layerIdeal (ν := ν₁ + ν₂) P lam (KLR.size ν₂)
  have hu : ∀ u : Triple ν₂ 1, u.IsViolated → ∀ b,
      ofStendhal P lam (ν₁ + ν₂)
        ((Placement.right ν₁ ν₂ lam).hom P (StendhalAlgebra.e P _ u * b)) ∈ J := by
    intro u ⟨i, l, hl⟩ b
    rw [map_mul, map_mul, Placement.hom_e, Placement.idem, map_sum]
    refine Ideal.mul_mem_right _ _ (sum_mem fun c _ => e_mem_layerIdeal P lam ?_)
    rw [(Placement.right ν₁ ν₂ lam).val_place]
    obtain ⟨hcut, hlen, -, -, -⟩ := exists_leftPart u
    have hne : leftPart u.1 ≠ [] := fun h0 => by
      rw [h0, List.nil_append, hl] at hcut
      simp at hcut
    have htail : tailLength ((Placement.right ν₁ ν₂ lam).pre c ++ u.1 ++
        (Placement.right ν₁ ν₂ lam).post c) = tailLength u.1 := by
      show tailLength (c.1 ++ u.1 ++ []) = _
      rw [List.append_nil]
      conv_lhs => rw [hcut, ← List.append_assoc, (tailBlock_eq _ _).2.1]
      exact hlen
    have := List.length_pos_of_ne_nil hne
    have := (exists_leftPart u).2.2.2.1
    rw [htail]
    omega
  have key : ∀ a, ofStendhal P lam (ν₁ + ν₂) ((Placement.right ν₁ ν₂ lam).hom P (a * y)) ∈ J := by
    have hmem := AddsLastStrand.mem_span_violated (P := P) hy
    clear hy
    induction hmem using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨u, b, hu', rfl⟩ := hg
      intro a
      rw [map_mul, map_mul]
      exact Ideal.mul_mem_left _ _ (hu u hu' b)
    | zero => intro a; simp
    | add g g' _ _ hg hg' => intro a; rw [mul_add, map_add, map_add]; exact add_mem (hg a) (hg' a)
    | smul c g _ hg => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hg _
  simpa using key 1

/-- The graded dimension of one red strand does not depend on how its label is written. -/
lemma blockDim_eq_gdim {μ : I → ℕ} {ν₂ : I →₀ ℕ} (lam₂ : Fin 1 → I → ℕ)
    (h : lam₂ = fun _ => μ) (t z : Triple ν₂ 1) {B B' : List I}
    (ht : t.1 = none :: B.map some) (hz : z.1 = none :: B'.map some) :
    blockDim P μ B B' = gdim P lam₂ t z := by
  subst h
  exact blockDim_eq t z ht hz

/-- A finite dimensional space of products has at most the product of the dimensions. -/
lemma finrank_span_range_le {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module k V]
    (f : ι → V) : Module.finrank k (Submodule.span k (Set.range f)) ≤ Fintype.card ι := by
  exact (finrank_span_le_card (R := k) (Set.range f)).trans (by
    rw [Set.toFinset_range]
    exact Finset.card_image_le)

/-- Projection to a degree. -/
abbrev degreeProj {m : ℕ} (lam : Fin m → I → ℕ) (ν : I →₀ ℕ) (i : ℤ) :
    TensorProductAlgebra P lam ν →+ TensorProductAlgebra P lam ν :=
  GradedRing.proj (TensorProductAlgebra.degreePiece P lam ν) i

/-- Projections of a homogeneous element. -/
lemma degreeProj_of_mem {m : ℕ} {lam : Fin m → I → ℕ} {ν : I →₀ ℕ} {i j : ℤ}
    {x : TensorProductAlgebra P lam ν} (hx : x ∈ TensorProductAlgebra.degreePiece P lam ν i) :
    degreeProj lam ν j x = if i = j then x else 0 := by
  rw [degreeProj, GradedRing.proj_apply]
  split_ifs with h
  · subst h
    exact DirectSum.decompose_of_mem_same _ hx
  · exact DirectSum.decompose_of_mem_ne _ hx h

/-- A projection commutes with multiplication by homogeneous elements. -/
lemma degreeProj_mul {m : ℕ} {lam : Fin m → I → ℕ} {ν : I →₀ ℕ} {d : ℤ}
    {y : TensorProductAlgebra P lam ν} (hy : y ∈ TensorProductAlgebra.degreePiece P lam ν d)
    (j : ℤ) (x : TensorProductAlgebra P lam ν) :
    degreeProj lam ν j (x * y) = degreeProj lam ν (j - d) x * y ∧
      degreeProj lam ν j (y * x) = y * degreeProj lam ν (j - d) x := by
  induction x using DirectSum.Decomposition.inductionOn
    (TensorProductAlgebra.degreePiece P lam ν) with
  | zero => simp
  | @homogeneous i x =>
    rw [degreeProj_of_mem (SetLike.GradedMul.mul_mem x.2 hy),
      degreeProj_of_mem (SetLike.GradedMul.mul_mem hy x.2), degreeProj_of_mem x.2]
    constructor <;>
    · by_cases h : i = j - d
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
        simp
  | add x x' h h' =>
    rw [add_mul, mul_add, map_add, map_add, map_add, h.1, h.2, h'.1, h'.2, add_mul, mul_add]
    exact ⟨rfl, rfl⟩

/-- An element between two triples splits into elements of their corners. -/
lemma exists_sum_corner {m : ℕ} {lam : Fin m → I → ℕ} {ν : I →₀ ℕ} (t z : Triple ν m)
    {x : TensorProductAlgebra P lam ν} (h1 : TensorProductAlgebra.e P lam t * x = x)
    (h2 : x * TensorProductAlgebra.e P lam z = x) :
    ∃ (S : Finset ℤ) (f : ℤ → TensorProductAlgebra P lam ν),
      x = ∑ i ∈ S, f i ∧ ∀ i, f i ∈ corner P lam t z i := by
  refine ⟨(DirectSum.decompose (TensorProductAlgebra.degreePiece P lam ν) x).support,
    fun i => degreeProj lam ν i x, (DirectSum.sum_support_decompose _ x).symm, fun i =>
      ⟨SetLike.coe_mem _, ?_, ?_⟩⟩
  · have := (degreeProj_mul (TensorProductAlgebra.e_mem_degreePiece P lam t) i x).2
    rw [h1, sub_zero] at this
    exact this.symm
  · have := (degreeProj_mul (TensorProductAlgebra.e_mem_degreePiece P lam z) i x).1
    rw [h2, sub_zero] at this
    exact this.symm

/-- The middles between juxtaposed triples. -/
lemma exists_middle_append {ν₁ ν₂ : I →₀ ℕ} (u' u : Triple ν₁ ℓ) (c' c : Triple ν₂ 1)
    {S' S : List I} (hc' : c'.1 = none :: S'.map some) (hc : c.1 = none :: S.map some) :
    ∃ M : ℤ → Submodule k (TensorProductAlgebra P lam (ν₁ + ν₂)),
      (∀ i, M i ≤ corner P lam (u'.append c') (u.append c) i) ∧
      (∀ b ∈ (stendhalCutSetting P lam (ν₁ + ν₂)).blocks (KLR.size (ν₁ + ν₂) + (ℓ + 1))
          (KLR.size ν₁ + ℓ),
        ofStendhal P lam (ν₁ + ν₂) (StendhalAlgebra.e P lam (u'.append c') * b *
          StendhalAlgebra.e P lam (u.append c)) ∈
            (⨆ i, M i) ⊔ layerSpace (ν := ν₁ + ν₂) P lam (KLR.size ν₂)) ∧
      ∀ i, (Module.finrank k (M i) : ℤ) ≤
        (blockDim P (lam (Fin.last ℓ)) S' S *
          layerCount P (fun m => redValue lam m) u'.1 u.1).coeff i := by
  set lam₁ : Fin ℓ → I → ℕ := fun a => lam (Fin.castAdd 1 a)
  set lam₂ : Fin 1 → I → ℕ := fun b => lam (Fin.natAdd ℓ b)
  let g₁ := gdim P lam₁ u' u
  let g₂ := gdim P lam₂ c' c
  have hg₂ : blockDim P (lam (Fin.last ℓ)) S' S = g₂ :=
    blockDim_eq_gdim lam₂ (funext fun b => by rw [Subsingleton.elim b 0]; rfl) c' c hc' hc
  have hg₁ : layerCount P (fun m => redValue lam m) u'.1 u.1 = g₁ :=
    (gdim_eq_layerCount u'.1 ℓ lam₁ ν₁ u' u rfl _ fun m => funext fun i =>
      redValue_fin (lam := lam) (m' := m.castSucc) rfl i).symm
  rw [hg₂, hg₁]
  let β₁ := fun i => Module.finBasis k (corner P lam₁ u' u i)
  let β₂ := fun i => Module.finBasis k (corner P lam₂ c' c i)
  have hlift : ∀ i (x : corner P lam₂ c' c i), ∃ y ∈ StendhalAlgebra.degreePiece P lam₂ ν₂ i,
      ofStendhal P lam₂ ν₂ y = x ∧ StendhalAlgebra.e P lam₂ c' * y = y ∧
        y * StendhalAlgebra.e P lam₂ c = y := by
    intro i x
    obtain ⟨y, hy, hyx⟩ := x.2.1
    refine ⟨StendhalAlgebra.e P lam₂ c' * y * StendhalAlgebra.e P lam₂ c, ?_, ?_, ?_, ?_⟩
    · have := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem
        (show StendhalAlgebra.e P lam₂ c' ∈ StendhalAlgebra.degreePiece P lam₂ ν₂ 0 from
          Submodule.subset_span (HasDegree.e c')) hy)
        (show StendhalAlgebra.e P lam₂ c ∈ StendhalAlgebra.degreePiece P lam₂ ν₂ 0 from
          Submodule.subset_span (HasDegree.e c))
      simpa using this
    · rw [map_mul, map_mul, show ofStendhal P lam₂ ν₂ y = x from hyx]
      exact (congrArg (· * _) x.2.2.1).trans x.2.2.2
    · rw [← mul_assoc, ← mul_assoc, StendhalAlgebra.e_mul_self]
    · rw [mul_assoc, StendhalAlgebra.e_mul_self]
  choose lift hliftdeg hliftmap hliftl hliftr using hlift
  let Ψ : TensorProductAlgebra P lam₁ ν₁ → StendhalAlgebra P lam₂ ν₂ →
      TensorProductAlgebra P lam (ν₁ + ν₂) := fun a b =>
    TensorProductAlgebra.juxtapose P lam ν₁ ν₂ (a ⊗ₜ b)
  let gen : ∀ i : ℤ, (Σ j : g₁.coeff.support, Fin (Module.finrank k (corner P lam₁ u' u (j : ℤ))) ×
      Fin (Module.finrank k (corner P lam₂ c' c (i - (j : ℤ))))) →
      TensorProductAlgebra P lam (ν₁ + ν₂) :=
    fun i x => Ψ (β₁ _ x.2.1 : TensorProductAlgebra P lam₁ ν₁) (lift _ (β₂ _ x.2.2))
  have he : ∀ (v : Triple ν₁ ℓ) (d : Triple ν₂ 1),
      TensorProductAlgebra.e P lam (v.append d) =
        Ψ (TensorProductAlgebra.e P lam₁ v) (StendhalAlgebra.e P lam₂ d) := fun v d => by
    show _ = TensorProductAlgebra.juxtapose P lam ν₁ ν₂ _
    rw [TensorProductAlgebra.e, TensorProductAlgebra.e, TensorProductAlgebra.juxtapose_ofStendhal,
      StendhalAlgebra.juxtapose_e]
  refine ⟨fun i => Submodule.span k (Set.range (gen i)), fun i => Submodule.span_le.2 ?_,
    fun b hb => ?_, fun i => ?_⟩
  · rintro _ ⟨⟨j, p₁, p₂⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have := TensorProductAlgebra.juxtapose_mem_degreePiece P lam ν₁ ν₂ (β₁ (j : ℤ) p₁).2.1
        (hliftdeg (i - (j : ℤ)) (β₂ _ p₂))
      simpa [gen, Ψ] using this
    · rw [he]
      show TensorProductAlgebra.juxtapose P lam ν₁ ν₂ _ * _ = _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, (β₁ (j : ℤ) p₁).2.2.1, hliftl]
    · rw [he]
      show _ * TensorProductAlgebra.juxtapose P lam ν₁ ν₂ _ = _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, (β₁ (j : ℤ) p₁).2.2.2, hliftr]
  · set MJ := (⨆ i, Submodule.span k (Set.range (gen i))) ⊔
      layerSpace (ν := ν₁ + ν₂) P lam (KLR.size ν₂)
    refine (Submodule.span_le.2 ?_ : _ ≤ MJ.comap (ofStendhal P lam (ν₁ + ν₂)).toLinearMap)
      ((e_mul_blocks_mul_e_mem P lam hb u' c' (by simp [IsLastBlock, hc'])).1 u c)
    rintro _ ⟨a, a', rfl⟩
    show ofStendhal P lam (ν₁ + ν₂) _ ∈ MJ
    rw [← TensorProductAlgebra.juxtapose_ofStendhal]
    set X := ofStendhal P lam₁ ν₁
      (StendhalAlgebra.e P lam₁ u' * a * StendhalAlgebra.e P lam₁ u) with hX
    obtain ⟨S₁, f₁, hf₁, hf₁'⟩ := exists_sum_corner u' u (x := X)
      (by rw [hX, TensorProductAlgebra.e, ← map_mul, ← mul_assoc, ← mul_assoc,
        StendhalAlgebra.e_mul_self])
      (by rw [hX, TensorProductAlgebra.e, ← map_mul, mul_assoc, StendhalAlgebra.e_mul_self])
    set Y := StendhalAlgebra.e P lam₂ c' * a' * StendhalAlgebra.e P lam₂ c with hY
    obtain ⟨S₂, f₂, hf₂, hf₂'⟩ := exists_sum_corner c' c (x := ofStendhal P lam₂ ν₂ Y)
      (by rw [hY, TensorProductAlgebra.e, ← map_mul, ← mul_assoc, ← mul_assoc,
        StendhalAlgebra.e_mul_self])
      (by rw [hY, TensorProductAlgebra.e, ← map_mul, mul_assoc, StendhalAlgebra.e_mul_self])
    let comb : ℤ → StendhalAlgebra P lam₂ ν₂ := fun j =>
      ∑ p, (β₂ j).repr ⟨f₂ j, hf₂' j⟩ p • lift j (β₂ j p)
    have hY' : ofStendhal P lam₂ ν₂ (Y - ∑ j ∈ S₂, comb j) = 0 := by
      rw [map_sub, map_sum, hf₂, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [sub_eq_zero, map_sum]
      conv_lhs => rw [show f₂ j = ((⟨f₂ j, hf₂' j⟩ : corner P lam₂ c' c j) :
        TensorProductAlgebra P lam₂ ν₂) from rfl, ← (β₂ j).sum_repr ⟨f₂ j, hf₂' j⟩]
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_smul, hliftmap]
    show TensorProductAlgebra.juxtapose P lam ν₁ ν₂ (X ⊗ₜ Y) ∈ MJ
    rw [show Y = (Y - ∑ j ∈ S₂, comb j) + ∑ j ∈ S₂, comb j by abel, TensorProduct.tmul_add,
      map_add]
    refine add_mem (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
    · show TensorProductAlgebra.juxtapose P lam ν₁ ν₂ _ ∈ layerIdeal P lam (KLR.size ν₂)
      rw [TensorProductAlgebra.juxtapose, NonUnitalAlgHom.mulTensor_tmul]
      exact Ideal.mul_mem_left _ _ (ofStendhal_right_mem hY')
    · rw [hf₁, TensorProduct.sum_tmul, map_sum]
      refine sum_mem fun j₁ _ => ?_
      by_cases hj₁ : j₁ ∈ g₁.coeff.support
      swap
      · have hzero : Module.finrank k (corner P lam₁ u' u j₁) = 0 := by
          have := Finsupp.notMem_support_iff.1 hj₁
          rw [TensorProductAlgebra.coeff_gdim] at this
          exact_mod_cast this
        have hbot := Submodule.finrank_eq_zero.1 hzero
        rw [show f₁ j₁ = 0 from (Submodule.mem_bot k).1 (hbot ▸ hf₁' j₁), TensorProduct.zero_tmul,
          map_zero]
        exact zero_mem _
      rw [TensorProduct.tmul_sum, map_sum]
      refine sum_mem fun j₂ _ => Submodule.mem_iSup_of_mem (j₁ + j₂) ?_
      show TensorProductAlgebra.juxtapose P lam ν₁ ν₂ (_ ⊗ₜ comb j₂) ∈ _
      rw [show f₁ j₁ = ((⟨f₁ j₁, hf₁' j₁⟩ : corner P lam₁ u' u j₁) :
        TensorProductAlgebra P lam₁ ν₁) from rfl, ← (β₁ j₁).sum_repr ⟨f₁ j₁, hf₁' j₁⟩]
      simp only [Submodule.coe_sum, Submodule.coe_smul, TensorProduct.sum_tmul, map_sum, comb,
        TensorProduct.tmul_sum, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul]
      refine sum_mem fun p₂ _ => Submodule.smul_mem _ _ (sum_mem fun p₁ _ => Submodule.smul_mem _ _
        ?_)
      suffices key : ∀ i, i = j₂ → ∀ p : Fin (Module.finrank k (corner P lam₂ c' c i)),
          Ψ (β₁ j₁ p₁ : TensorProductAlgebra P lam₁ ν₁) (lift i (β₂ i p)) ∈
            Submodule.span k (Set.range (gen (j₁ + j₂))) from key j₂ rfl p₂
      intro i hi p
      obtain rfl : i = j₁ + j₂ - j₁ := by omega
      exact Submodule.subset_span ⟨⟨⟨j₁, hj₁⟩, p₁, p⟩, rfl⟩
  · refine (Nat.cast_le.2 (finrank_span_range_le (gen i))).trans ?_
    rw [Fintype.card_sigma, Nat.cast_sum, mul_comm]
    have hcoeff : (g₁ * g₂).coeff i =
        ∑ j ∈ g₁.coeff.support, g₁.coeff j * g₂.coeff (i - j) := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.sum, Finset.sum_eq_single (i - j)]
      · rw [if_pos (add_sub_cancel j i)]
      · intro b _ hb
        rw [if_neg fun h => hb (eq_sub_of_add_eq' h)]
      · intro h
        rw [Finsupp.notMem_support_iff.1 h]
        simp
    rw [hcoeff, ← Finset.sum_coe_sort g₁.coeff.support]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      TensorProductAlgebra.coeff_gdim, TensorProductAlgebra.coeff_gdim]

/-- The colours and the red strands of a list. -/
lemma coe_eq_map_some_add (l : List (Option I)) : (l : Multiset (Option I)) =
    ((l.filterMap id : List I) : Multiset I).map some + Multiset.replicate (redCount l) none := by
  induction l with
  | nil => simp [redCount]
  | cons p l ih =>
    cases p with
    | none =>
      rw [← Multiset.cons_coe, ih, List.filterMap_cons_none rfl, redCount, Multiset.replicate_succ,
        Multiset.add_cons]
    | some b =>
      rw [← Multiset.cons_coe, ih, List.filterMap_cons_some (f := id) rfl, redCount,
        ← Multiset.cons_coe, Multiset.map_cons, Multiset.cons_add]

/-- The content of a triple split at a red strand. -/
lemma toMultiset_eq_add {t : Triple ν (ℓ + 1)} {A : List (Option I)} {S : List I}
    (hw : t.1 = A ++ none :: S.map some) (hred : redCount A = ℓ) :
    Finsupp.toMultiset ν = ((A.filterMap id : List I) : Multiset I) + (S : Multiset I) := by
  have h := t.2
  rw [hw, ← Multiset.coe_add, coe_eq_map_some_add A, hred, ← Multiset.cons_coe,
    ← Multiset.map_coe] at h
  refine Multiset.map_injective (Option.some_injective I) ?_
  refine add_right_cancel (b := Multiset.replicate (ℓ + 1) none) (h.symm.trans ?_)
  rw [Multiset.map_add, Multiset.replicate_succ, ← Multiset.singleton_add, ← Multiset.singleton_add]
  abel

/-- Between triples of one rank, what keeps to the two sides lies modulo lower rank in graded
spaces no larger than the algebras of the two sides. -/
theorem exists_middle {q : ℕ} (t' t : Triple ν (ℓ + 1)) (ht' : tailLength t'.1 = q)
    (ht : tailLength t.1 = q) :
    ∃ M : ℤ → Submodule k (TensorProductAlgebra P lam ν),
      (∀ i, M i ≤ corner P lam t' t i) ∧
      (∀ b ∈ (stendhalCutSetting P lam ν).blocks (KLR.size ν + (ℓ + 1))
          (KLR.size ν + (ℓ + 1) - (q + 1)),
        ofStendhal P lam ν (StendhalAlgebra.e P lam t' * b * StendhalAlgebra.e P lam t) ∈
          (⨆ i, M i) ⊔ layerSpace P lam q) ∧
      ∀ i, (Module.finrank k (M i) : ℤ) ≤
        (blockDim P (lam (Fin.last ℓ)) (tailBlock t'.1).reverse (tailBlock t.1).reverse *
          layerCount P (fun m => redValue lam m) (leftPart t'.1) (leftPart t.1)).coeff i := by
  obtain ⟨hw', hlen', hred', hN', -⟩ := exists_leftPart t'
  obtain ⟨hw, hlen, hred, hN, -⟩ := exists_leftPart t
  rw [← List.length_reverse] at hlen' hlen
  generalize leftPart t'.1 = A' at *
  generalize leftPart t.1 = A at *
  generalize hgen' : (tailBlock t'.1).reverse = S' at *
  generalize hgen : (tailBlock t.1).reverse = S at *
  obtain ⟨ν₂, hν₂⟩ : ∃ ν₂ : I →₀ ℕ, Finsupp.toMultiset ν₂ = (S' : Multiset I) :=
    ⟨_, Multiset.toFinsupp_toMultiset _⟩
  obtain ⟨ν₁, hν₁⟩ : ∃ ν₁ : I →₀ ℕ,
      Finsupp.toMultiset ν₁ = ((A'.filterMap id : List I) : Multiset I) :=
    ⟨_, Multiset.toFinsupp_toMultiset _⟩
  obtain rfl : ν = ν₁ + ν₂ := by
    rw [← Finsupp.toMultiset_toFinsupp ν, toMultiset_eq_add hw' hred', ← hν₁, ← hν₂, ← map_add,
      Finsupp.toMultiset_toFinsupp]
  have hsize : KLR.size ν₂ = q := by
    show Multiset.card (Finsupp.toMultiset ν₂) = _
    rw [hν₂, Multiset.coe_card, hlen', ht']
  let u' : Triple ν₁ ℓ := ⟨A', by rw [coe_eq_map_some_add A', hred', hν₁]⟩
  let c' : Triple ν₂ 1 := blockTriple S' ν₂ hν₂.symm
  have ht'eq : t' = u'.append c' := Triple.ext hw'
  have hr : KLR.size (ν₁ + ν₂) + (ℓ + 1) - (q + 1) = KLR.size ν₁ + ℓ := by
    rw [KLR.size_add]; omega
  rw [hr, ht'eq, ← hsize]
  by_cases hperm : (S : Multiset I) = S'
  swap
  · refine ⟨fun _ => ⊥, fun _ => bot_le, fun b hb => ?_, fun i => by
      rw [blockDim_eq_zero hperm, zero_mul]; simp⟩
    rw [(e_mul_blocks_mul_e_mem P lam hb u' c' rfl).2 t fun u c hc he => hperm ?_, map_zero]
    · exact zero_mem _
    · obtain ⟨hc1, -, hc0, -, -⟩ := exists_leftPart c
      have hS : S = (tailBlock c.1).reverse := by
        rw [← hgen, ← he, Triple.append_val]
        conv_lhs => rw [hc1, ← List.append_assoc, (tailBlock_eq _ _).1]
      have hnil : leftPart c.1 = [] := by
        rcases hh : leftPart c.1 with _ | ⟨p, l⟩
        · rfl
        · rw [IsLastBlock, hc1, hh] at hc
          simp at hc
          subst hc
          rw [hh] at hc0
          simp [redCount] at hc0
      have h2 := c.2
      rw [hc1, hnil, List.nil_append, ← hS, Multiset.replicate_one, add_comm,
        Multiset.singleton_add, ← Multiset.cons_coe, Multiset.cons_inj_right,
        ← Multiset.map_coe] at h2
      rw [Multiset.map_injective (Option.some_injective I) h2, hν₂]
  let u : Triple ν₁ ℓ := ⟨A, by
    rw [coe_eq_map_some_add A, hred]
    have h := toMultiset_eq_add hw hred
    rw [map_add, hperm, hν₂] at h
    rw [add_right_cancel h]⟩
  let c : Triple ν₂ 1 := blockTriple S ν₂ (hperm.trans hν₂.symm)
  have hteq : t = u.append c := Triple.ext hw
  rw [hteq]
  exact exists_middle_append u' u c' c rfl rfl

end FloerLinks.Webster

end
