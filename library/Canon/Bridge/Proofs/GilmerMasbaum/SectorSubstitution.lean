/-
The relations of the single holes put together over all holes.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorRelation

/-!
# Substitution hole by hole

Links consist, in coordinates round each of finitely many holes, of two lollipops with meridians
or of a flat piece, and agree elsewhere.  The relation at one hole holds whatever stands at the
others, so the sum over all choices of lollipops at all holes is the product of the factors times
the sum over the flat pieces, and it vanishes if one hole gives zero.

## Main results

* `Fintype.sum_prod_smul_eq_of_forall_update`: the substitution.
* `Canon.BHMVPlanar.sum_smul_mk_sectors_eq`: the sum over the holes.
* `Canon.BHMVPlanar.sum_smul_mk_sectors_eq_zero`: a hole which gives zero.
-/

noncomputable section

open Set Function Module Bundle CategoryTheory
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle IsPositiveEmbedding)
open Canon.Skein.Encircling (rootPoly)
open Canon.Skein.LineKink (Space)
open scoped Manifold ContDiff

namespace Fintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : ι → Type*} {K V : Type*}
  [CommRing K] [AddCommGroup V] [Module K V]

/-- A sum over choices splits at one index. -/
theorem sum_prod_smul_eq_sum_update {γ : ι → Type*} [∀ k, Fintype (γ k)] (w : ∀ k, γ k → K)
    (val : (∀ k, γ k) → V) (k : ι) (x₀ : γ k) :
    ∑ f, (∏ j, w j (f j)) • val f =
      ∑ r : ∀ j : {j // j ≠ k}, γ j, (∏ j : {j // j ≠ k}, w j (r j)) •
        ∑ x, w k x • val (update ((Equiv.piSplitAt k γ).symm (x₀, r)) k x) := by
  rw [← (Equiv.piSplitAt k γ).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : update ((Equiv.piSplitAt k γ).symm (x₀, r)) k x =
      (Equiv.piSplitAt k γ).symm (x, r) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp [Equiv.piSplitAt_symm_apply]
    · simp [hj, Equiv.piSplitAt_symm_apply]
  rw [he, smul_smul, Fintype.prod_eq_mul_prod_compl k, mul_comm,
    Finset.prod_subtype (F := inferInstance) (p := (· ≠ k)) ({k}ᶜ : Finset ι) (by simp)]
  congr 2
  · exact Finset.prod_congr rfl fun j _ => by simp [Equiv.piSplitAt_symm_apply, j.2]
  · simp [Equiv.piSplitAt_symm_apply]

/-- A sum over choices whose weights vanish outside the images of injections runs over these. -/
theorem sum_prod_smul_eq_sum_range {γ δ : ι → Type*} [∀ k, Fintype (γ k)] [∀ k, Fintype (δ k)]
    (i : ∀ k, γ k → δ k) (hi : ∀ k, Injective (i k)) (u : ∀ k, δ k → K) (val : (∀ k, δ k) → V)
    (hu : ∀ k z, z ∉ range (i k) → u k z = 0) :
    ∑ σ, (∏ k, u k (σ k)) • val σ =
      ∑ f : ∀ k, γ k, (∏ k, u k (i k (f k))) • val fun k => i k (f k) := by
  refine ((Finset.sum_map Finset.univ ⟨fun (f : ∀ k, γ k) k => i k (f k), fun f f' e =>
    funext fun k => hi k (congrFun e k)⟩ fun σ => (∏ k, u k (σ k)) • val σ).symm.trans
    (Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => ?_)).symm
  obtain ⟨k, hk⟩ : ∃ k, σ k ∉ range (i k) := by
    by_contra hne
    choose f hf using fun k => not_not.1 ((not_exists.1 hne) k)
    exact hσ (Finset.mem_map.2 ⟨f, Finset.mem_univ _, funext hf⟩)
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (hu k _ hk), zero_smul]

variable [∀ k, Fintype (α k)] [∀ k, Fintype (β k)]

/-- **Substitution index by index.** If at each index the first alternatives give, whatever stands
at the other indices, `s k` times the second ones, they do so at all indices together. -/
theorem sum_prod_smul_eq_of_forall_update (a : ∀ k, α k → K) (b : ∀ k, β k → K) (s : ι → K)
    (val : (∀ k, α k ⊕ β k) → V)
    (h : ∀ k σ, ∑ x, a k x • val (update σ k (.inl x)) =
      s k • ∑ y, b k y • val (update σ k (.inr y))) :
    ∑ f : ∀ k, α k, (∏ k, a k (f k)) • val (fun k => .inl (f k)) =
      (∏ k, s k) • ∑ g : ∀ k, β k, (∏ k, b k (g k)) • val (fun k => .inr (g k)) := by
  classical
  let w : Finset ι → ∀ k, α k ⊕ β k → K := fun T k =>
    Sum.elim (fun x => if k ∈ T then 0 else a k x) fun y => if k ∈ T then s k * b k y else 0
  let Ψ : Finset ι → V := fun T => ∑ σ, (∏ k, w T k (σ k)) • val σ
  have key : ∀ T, Ψ T = Ψ ∅ := fun T => by
    induction T using Finset.induction with
    | empty => rfl
    | insert k T hk ih =>
      refine (Eq.trans ?_ ih :)
      simp only [Ψ]
      rcases isEmpty_or_nonempty (α k ⊕ β k) with he | ⟨⟨x₀⟩⟩
      · have : IsEmpty (∀ j, α j ⊕ β j) := ⟨fun σ => he.false (σ k)⟩
        simp
      rw [sum_prod_smul_eq_sum_update _ val k x₀, sum_prod_smul_eq_sum_update (w T) val k x₀]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      · exact Finset.prod_congr rfl fun j _ => by simp [w, j.2]
      · simp [w, hk, ← smul_smul, ← Finset.smul_sum, h]
  have e := key Finset.univ
  simp only [Ψ] at e
  rw [sum_prod_smul_eq_sum_range (γ := β) (fun _ => .inr) (fun _ => Sum.inr_injective)
      (w Finset.univ) val (fun k z hz => ?_),
    sum_prod_smul_eq_sum_range (γ := α) (fun _ => .inl) (fun _ => Sum.inl_injective)
      (w ∅) val (fun k z hz => ?_)] at e
  · simpa [w, Finset.prod_mul_distrib, Finset.smul_sum, smul_smul] using e.symm
  · rcases z with z | z
    exacts [absurd (mem_range_self z) hz, by simp [w]]
  · rcases z with z | z
    exacts [by simp [w], absurd (mem_range_self z) hz]

/-- An index at which the alternatives give zero, whatever stands elsewhere, annihilates the
sum. -/
theorem sum_prod_smul_eq_zero_of_update (a : ∀ k, α k → K) (val : (∀ k, α k) → V) {k : ι}
    (h : ∀ σ, ∑ x, a k x • val (update σ k x) = 0) :
    ∑ f : ∀ j, α j, (∏ j, a j (f j)) • val f = 0 := by
  rcases isEmpty_or_nonempty (α k) with he | ⟨⟨x₀⟩⟩
  · have : IsEmpty (∀ j, α j) := ⟨fun σ => he.false (σ k)⟩
    simp
  · simp [sum_prod_smul_eq_sum_update a val k x₀, h]

end Fintype

namespace Canon.BHMVPlanar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {K : Type*} [Field K] {A : Kˣ} {δ : K} {o : ManifoldOrientation I M}
  (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) (hE : finrank ℝ E = 3)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : ι → Space → M}
  (hΦ : ∀ i, IsPositiveEmbedding o (Φ i))
  (hd : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)))

/-- A choice of the lollipops and the number of meridians at a hole. -/
abbrev SectorChoice {m n : ℕ} (a b : Fin 1 → ℕ) (q : Polynomial K) : Type :=
  (PlanarMatching m (petalSize a) × PlanarMatching (petalSize b) n) × Fin (q.natDegree + 1)

variable {a b : ι → Fin 1 → ℕ}
  (B : ∀ i j, PetalBox (netHeight 1) (petalCentre j) (a i j) (b i j))
  {q : Polynomial K} (hq : ∀ i, rootPoly A (a i 0 + b i 0) ∣ q)
  (hdet : ∀ i, IsUnit (TL.gramMatrix δ (a i 0 + b i 0)).det)
  {m n : ι → ℕ} {x : ∀ i, Fin (m i) → ℝ} {x' : ∀ i, Fin (n i) → ℝ}
  (hx : ∀ i r, |x i r - 3| < 2) (hx' : ∀ i r, |x' i r - 3| < 2)
  (hxi : ∀ i, Injective (x i)) (hxi' : ∀ i, Injective (x' i))
  (cP : ∀ i, PlanarMatching (m i) (petalSize (a i)) → K)
  (cR : ∀ i, PlanarMatching (petalSize (b i)) (n i) → K)
  {T₁ : ∀ i, PlanarMatching (m i) (petalSize (a i)) → Set (ℝ × ℝ)}
  {T₂ : ∀ i, PlanarMatching (petalSize (b i)) (n i) → Set (ℝ × ℝ)}
  {k₁ : ∀ i, PlanarMatching (m i) (petalSize (a i)) → ℕ}
  {k₂ : ∀ i, PlanarMatching (petalSize (b i)) (n i) → ℕ}
  (hT₁ : ∀ i P, IsPlanarTangle (x i) (petalRow (a i)) (-2) (-(4 / 5)) (T₁ i P) P (k₁ i P))
  (hT₁' : ∀ i P, ∀ w ∈ T₁ i P, |w.1 - 3| < 2)
  (hT₂ : ∀ i R, IsPlanarTangle (petalRow (b i)) (x' i) (netHeight 1 + 4 / 5) 9 (T₂ i R) R (k₂ i R))
  (hT₂' : ∀ i R, ∀ w ∈ T₂ i R, |w.1 - 3| < 2)
  {τ : ℕ → Finset ℝ} (hτ : ∀ i ≤ q.natDegree, (τ i).card = i ∧ ∀ t ∈ τ i, |t| < 3 / 4)
  {O : Set (TangentBundle I M)} (hO : ∀ i, Disjoint (TotalSpace.proj '' O) (range (Φ i)))

/-- The weight of a choice at a hole. -/
def sectorWeight (i : ι) (z : SectorChoice (m := m i) (n := n i) (a i) (b i) q) : K :=
  cP i z.1.1 * (δ ^ k₁ i z.1.1)⁻¹ * (cR i z.1.2 * (δ ^ k₂ i z.1.2)⁻¹ * q.coeff z.2)

variable (I T₁ T₂ τ) in
/-- The framed points of a choice at a hole. -/
def sectorChoiceSet (i : ι) (z : SectorChoice (m := m i) (n := n i) (a i) (b i) q) :
    Set (TangentBundle I M) :=
  sectorLinkSet I (Φ i) (B i) (x i) (x' i) (T₁ i z.1.1) (T₂ i z.1.2) (τ z.2)

omit [DecidableEq ι] [Fintype ι] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
lemma flatLinkSet_proj_subset (i : ι) (W : Set (ℝ × ℝ)) :
    TotalSpace.proj '' flatLinkSet I (Φ i) (x i) (x' i) W ⊆ range (Φ i) := by
  rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
  exact mem_range_self _

omit [DecidableEq ι] [Fintype ι] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
lemma sectorChoiceSet_proj_subset (i : ι) (z : SectorChoice (m := m i) (n := n i) (a i) (b i) q) :
    TotalSpace.proj '' sectorChoiceSet I B (Φ := Φ) (x := x) (x' := x') T₁ T₂ τ i z ⊆
      range (Φ i) := by
  rintro _ ⟨_, ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩, rfl⟩ <;> exact mem_range_self _

include hδA hδ hE hΦ hd hq hdet hx hx' hxi hxi' hT₁ hT₁' hT₂ hT₂' hτ hO

omit [Fintype ι] in
/-- The relation at one hole, whatever stands at the others. -/
lemma sum_sectorWeight_smul_eq (k : ι) {γ : ι → Type*} (S : ∀ i, γ i → Set (TangentBundle I M))
    (hS : ∀ i z, TotalSpace.proj '' S i z ⊆ range (Φ i)) (σ : ∀ i, γ i)
    (inl : SectorChoice (m := m k) (n := n k) (a k) (b k) q → γ k)
    (hinl : ∀ z, S k (inl z) = sectorChoiceSet I B (Φ := Φ) (x := x) (x' := x') T₁ T₂ τ k z)
    {ν : Type*} [Fintype ν] (inr : ν → γ k) (cV : ν → K) {D : ν → PlanarMatching (m k) (n k)}
    {kV : ν → ℕ} {W : ν → Set (ℝ × ℝ)}
    (hW : ∀ v, IsPlanarTangle (stripRow (x k)) (stripRow (x' k)) (-1) 1 (W v) (D v) (kV v))
    (hW' : ∀ v, ∀ z ∈ W v, |z.1| < 1)
    (hinr : ∀ v, S k (inr v) = flatLinkSet I (Φ k) (x k) (x' k) (W v)) (s : K)
    (hTL : ∑ P, ∑ R, (cP k P * cR k R) •
        (TL.diagram δ P ≫ TL.petalBand δ (a k) (b k) ≫ TL.diagram δ R) =
      s • ∑ v, cV v • TL.diagram δ (D v))
    {L : (∀ i, γ i) → FramedLink I M} (hL : ∀ σ, (L σ).support = O ∪ ⋃ i, S i (σ i)) :
    ∑ z, sectorWeight cP cR (q := q) (δ := δ) (k₁ := k₁) (k₂ := k₂) k z •
        SkeinModule.mk o K A (L (update σ k (inl z))) =
      (q.eval δ * s) • ∑ v, (cV v * (δ ^ kV v)⁻¹) •
        SkeinModule.mk o K A (L (update σ k (inr v))) := by
  classical
  set O' : Set (TangentBundle I M) := O ∪ ⋃ (i) (_ : i ≠ k), S i (σ i)
  have hsup : ∀ g, (L (update σ k g)).support = O' ∪ S k g := fun g => by
    rw [hL, union_assoc]
    congr 1
    refine subset_antisymm (iUnion_subset fun i => ?_) (union_subset (iUnion₂_subset fun i hi => ?_)
      ?_)
    · by_cases hi : i = k
      · subst hi; simp
      · exact (by simp [hi] : S i (update σ k g i) = S i (σ i)).subset.trans
          (subset_union_of_subset_left (subset_iUnion₂ (s := fun i _ => S i (σ i)) i hi) _)
    · exact (by simp [hi] : S i (update σ k g i) = S i (σ i)).superset.trans
        (subset_iUnion (fun i => S i (update σ k g i)) i)
    · exact (by simp : S k (update σ k g k) = S k g).superset.trans
        (subset_iUnion (fun i => S i (update σ k g i)) k)
  have hO' : Disjoint (TotalSpace.proj '' O') (range (Φ k)) := by
    simp only [O', image_union, image_iUnion, disjoint_union_left, disjoint_iUnion_left]
    exact ⟨hO k, fun i hi => (hd hi).mono_left (hS i _)⟩
  let L' : PlanarMatching (m k) (petalSize (a k)) → PlanarMatching (petalSize (b k)) (n k) → ℕ →
      FramedLink I M := fun P R i =>
    if h : i < q.natDegree + 1 then L (update σ k (inl ((P, R), ⟨i, h⟩)))
    else FramedLink.emptyLink I M
  have h := sum_smul_mk_sector_eq hδA hδ hE (hΦ k) (B k) (hq k) (hdet k) (hx k) (hx' k) (hxi k)
    (hxi' k) (cP k) (cR k) (hT₁ k) (hT₁' k) (hT₂ k) (hT₂' k) hτ hO' (L := L')
    (fun P R i hi => by
      simp only [L', dif_pos (Nat.lt_succ_of_le hi), hsup, hinl, sectorChoiceSet])
    Finset.univ (fun v => s * cV v) (D := D) (k := kV) (W := W) (fun v _ => hW v)
    (fun v _ => hW' v) (V := fun v => L (update σ k (inr v)))
    (fun v _ => by rw [hsup, hinr])
    (by rw [hTL, Finset.smul_sum]; simp only [smul_smul])
  refine Eq.trans ?_ (h.trans ?_)
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun R _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => (cP k P * (δ ^ k₁ k P)⁻¹ *
      (cR k R * (δ ^ k₂ k R)⁻¹ * q.coeff i)) • SkeinModule.mk o K A (L' P R i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sectorWeight, L', dif_pos i.2]
  · simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun v _ => by congr 1; ring

/-- **The sum over all holes.** The links with lollipops at all holes give the flat ones, times
the values of the polynomial and the factors. -/
theorem sum_smul_mk_sectors_eq {ν : ι → Type*} [∀ i, Fintype (ν i)] (cV : ∀ i, ν i → K)
    {D : ∀ i, ν i → PlanarMatching (m i) (n i)} {kV : ∀ i, ν i → ℕ}
    {W : ∀ i, ν i → Set (ℝ × ℝ)}
    (hW : ∀ i v,
      IsPlanarTangle (stripRow (x i)) (stripRow (x' i)) (-1) 1 (W i v) (D i v) (kV i v))
    (hW' : ∀ i v, ∀ z ∈ W i v, |z.1| < 1) (s : ι → K)
    (hTL : ∀ i, ∑ P, ∑ R, (cP i P * cR i R) •
        (TL.diagram δ P ≫ TL.petalBand δ (a i) (b i) ≫ TL.diagram δ R) =
      s i • ∑ v, cV i v • TL.diagram δ (D i v))
    {L : (∀ i, SectorChoice (m := m i) (n := n i) (a i) (b i) q ⊕ ν i) → FramedLink I M}
    (hL : ∀ σ, (L σ).support = O ∪ ⋃ i,
      Sum.elim (sectorChoiceSet I B (Φ := Φ) (x := x) (x' := x') T₁ T₂ τ i)
        (fun v => flatLinkSet I (Φ i) (x i) (x' i) (W i v)) (σ i)) :
    ∑ f : ∀ i, SectorChoice (m := m i) (n := n i) (a i) (b i) q,
        (∏ i, sectorWeight cP cR (q := q) (δ := δ) (k₁ := k₁) (k₂ := k₂) i (f i)) •
          SkeinModule.mk o K A (L fun i => .inl (f i)) =
      (∏ i, q.eval δ * s i) • ∑ g : ∀ i, ν i, (∏ i, cV i (g i) * (δ ^ kV i (g i))⁻¹) •
        SkeinModule.mk o K A (L fun i => .inr (g i)) :=
  Fintype.sum_prod_smul_eq_of_forall_update
    (α := fun i => SectorChoice (m := m i) (n := n i) (a i) (b i) q) (β := ν)
    (sectorWeight cP cR (q := q) (δ := δ) (k₁ := k₁) (k₂ := k₂))
    (fun i v => cV i v * (δ ^ kV i v)⁻¹) (fun i => q.eval δ * s i)
    (fun σ => SkeinModule.mk o K A (L σ)) fun k σ =>
    sum_sectorWeight_smul_eq hδA hδ hE hΦ hd B hq hdet hx hx' hxi hxi' cP cR hT₁ hT₁' hT₂ hT₂'
      hτ hO k _ (fun i z => by
        rcases z with z | v
        exacts [sectorChoiceSet_proj_subset B i z, flatLinkSet_proj_subset i _])
      σ .inl (fun _ => rfl) .inr (cV k) (hW k) (hW' k) (fun _ => rfl) (s k) (hTL k) hL

/-- **A hole which gives zero.** If the band of one hole is zero, so is the sum. -/
theorem sum_smul_mk_sectors_eq_zero {k : ι}
    (hTL : ∑ P, ∑ R, (cP k P * cR k R) •
      (TL.diagram δ P ≫ TL.petalBand δ (a k) (b k) ≫ TL.diagram δ R) = 0)
    {L : (∀ i, SectorChoice (m := m i) (n := n i) (a i) (b i) q) → FramedLink I M}
    (hL : ∀ σ, (L σ).support =
      O ∪ ⋃ i, sectorChoiceSet I B (Φ := Φ) (x := x) (x' := x') T₁ T₂ τ i (σ i)) :
    ∑ f, (∏ i, sectorWeight cP cR (q := q) (δ := δ) (k₁ := k₁) (k₂ := k₂) i (f i)) •
      SkeinModule.mk o K A (L f) = 0 :=
  Fintype.sum_prod_smul_eq_zero_of_update _ _ fun σ => (sum_sectorWeight_smul_eq hδA hδ hE hΦ hd B
    hq hdet hx hx' hxi hxi' cP cR hT₁ hT₁' hT₂ hT₂' hτ hO k _
    (sectorChoiceSet_proj_subset B) σ id (fun _ => rfl) (ν := Empty) Empty.elim Empty.elim
    (D := Empty.elim) (kV := Empty.elim) (W := Empty.elim) (fun v => v.elim) (fun v => v.elim)
    (fun v => v.elim) 1 (by simpa using hTL) hL).trans (by simp)

end Canon.BHMVPlanar

end
