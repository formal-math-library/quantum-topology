/-
Nets of petals with another change of levels, and the caps of a concatenated row.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.GraphAppend
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlaneMove

/-!
# The caps of a concatenated row of petals

The caps of a matching of a concatenated row made of two matchings are those of the first and
those of the second shifted along the first axis.  A change of levels made for a longer row moves
the net of a shorter one by an isotopy in the handlebody.

## Main results

* `Canon.BHMVPlanar.capSets_append`;
* `Canon.BHMVPlanar.exists_link_wideNet`.
-/

noncomputable section

open Set Function Real Sum
open Canon.PlanarMatching (petalSize petalPlace petalNest rowMap)
open Canon.StrandShift (rowOffset)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift capCurve capSet capDepth)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

/-- A point of the plane moved along the first axis. -/
def axisShift (s : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + s, q.2)

/-- The caps of a matching of a row and of the nests of its petals, before the change of levels. -/
def rowCaps {g : ℕ} (a : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a)) : Set (ℝ × ℝ) :=
  capSet (petalRow a) (-1) 0 (rowMap D) ∪ capSet (petalRow a) 1 0 (rowMap (petalNest a))

lemma legPos_congr {n m : ℕ} (h : n = m) (i : Fin n) : legPos m (Fin.cast h i) = legPos n i := by
  subst h; rfl

/-- Consecutive petals of a longer row are a shifted row. -/
theorem petalRow_of_subrow {g G p o : ℕ} {a : Fin g → ℕ} {c : Fin G → ℕ} (ι : Fin g → Fin G)
    (hι : ∀ j, (ι j : ℕ) = p + j) (hc : ∀ j, c (ι j) = a j)
    (ho : ∀ j : Fin g, rowOffset c (ι j) = o + rowOffset a j)
    (e : Fin (petalSize a) → Fin (petalSize c)) (he : ∀ r, (e r : ℕ) = o + r)
    (r : Fin (petalSize a)) :
    petalRow c (e r) = petalRow a r + 3 * p ∧
      rowMap (petalNest c) (e r) = e (rowMap (petalNest a) r) := by
  obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
  have hpl : ∀ t (k : Fin (a j)), e (petalPlace a j t k) =
      petalPlace c (ι j) t (Fin.cast (hc j).symm k) := fun t k => Fin.ext (by
    rw [he, StrandShift.val_petalPlace_eq, StrandShift.val_petalPlace_eq, ho, Fin.val_cast, hc]
    omega)
  refine ⟨?_, ?_⟩
  · rw [hpl, petalRow_place, petalRow_place]
    cases s <;> simp only [legX, legPos_congr, petalCentre, hι, Nat.cast_add] <;> ring
  · rw [hpl, PlanarMatching.rowMap_petalNest, PlanarMatching.rowMap_petalNest, hpl]
    congr 1
    ext
    simp [Fin.val_rev, hc j]

/-- A cap of a longer row between two points of a shifted row. -/
lemma capCurve_subrow {n N o : ℕ} {x : Fin n → ℝ} {X : Fin N → ℝ} {s : ℝ} (e : Fin n → Fin N)
    (he : ∀ r, (e r : ℕ) = o + r) (hX : ∀ r, X (e r) = x r + s) (ν : ℝ) (i k : Fin n) (t : ℝ) :
    capCurve X ν (e i) (e k) t = axisShift s (capCurve x ν i k t) := by
  simp only [capCurve, capDepth, axisShift, hX, he, Nat.cast_add, add_sub_add_left_eq_sub,
    Prod.mk.injEq]
  exact ⟨by ring, trivial⟩

/-- The caps of two side by side involutions are those of each. -/
theorem capSet_sum {n m N : ℕ} {x : Fin n → ℝ} {y : Fin m → ℝ} {X : Fin N → ℝ} {s : ℝ}
    (h : n + m = N) (hx : ∀ r, X (Fin.cast h (Fin.castAdd m r)) = x r)
    (hy : ∀ r, X (Fin.cast h (Fin.natAdd n r)) = y r + s) (ν u : ℝ) {f : Fin n → Fin n}
    {f' : Fin m → Fin m} {F : Fin N → Fin N}
    (hf : ∀ r, F (Fin.cast h (Fin.castAdd m r)) = Fin.cast h (Fin.castAdd m (f r)))
    (hf' : ∀ r, F (Fin.cast h (Fin.natAdd n r)) = Fin.cast h (Fin.natAdd n (f' r))) :
    capSet X ν u F = capSet x ν u f ∪ axisShift s '' capSet y ν u f' := by
  subst h
  simp only [Fin.cast_eq_self] at hx hy hf hf'
  have h₁ : ∀ r, capCurve X ν (Fin.castAdd m r) (F (Fin.castAdd m r)) = capCurve x ν r (f r) :=
    fun r => funext fun t => by
      rw [hf, capCurve_subrow (s := 0) (o := 0) (Fin.castAdd m) (fun r => by simp)
        (fun r => by rw [hx, add_zero])]
      simp [axisShift]
  have h₂ : ∀ r, capCurve X ν (Fin.natAdd n r) (F (Fin.natAdd n r)) =
      axisShift s ∘ capCurve y ν r (f' r) := fun r => funext fun t => by
    rw [hf', comp_apply]
    exact capCurve_subrow (Fin.natAdd n) (fun r => Fin.val_natAdd ..) hy ν r _ t
  ext z
  simp only [capSet, mem_iUnion, mem_union, mem_image]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    induction i using Fin.addCases with
    | left r => exact .inl ⟨r, t, ht, by rw [h₁]⟩
    | right r => exact .inr ⟨_, ⟨r, t, ht, rfl⟩, by rw [h₂, comp_apply]⟩
  · rintro (⟨r, t, ht, rfl⟩ | ⟨_, ⟨r, t, ht, rfl⟩, rfl⟩)
    exacts [⟨Fin.castAdd m r, t, ht, by rw [h₁]⟩, ⟨Fin.natAdd n r, t, ht, by rw [h₂, comp_apply]⟩]

/-- The involution of a juxtaposition is that of each factor. -/
lemma rowMap_tensor_cast {n m N : ℕ} (h0 : 0 + 0 = 0) (h : n + m = N) (D : PlanarMatching 0 n)
    (E : PlanarMatching 0 m) :
    (∀ r, rowMap ((D.tensor E).cast h0 h) (Fin.cast h (Fin.castAdd m r)) =
        Fin.cast h (Fin.castAdd m (rowMap D r))) ∧
      ∀ r, rowMap ((D.tensor E).cast h0 h) (Fin.cast h (Fin.natAdd n r)) =
        Fin.cast h (Fin.natAdd n (rowMap E r)) := by
  subst h
  refine ⟨fun r => ?_, fun r => ?_⟩ <;> apply Sum.inr_injective (α := Fin 0) <;>
    rw [← PlanarMatching.partner_inr_eq]
  · refine (PlanarMatching.tensor_partner D E (inl (inr r))).trans ?_
    rw [Sum.map_inl, PlanarMatching.partner_inr_eq]
    rfl
  · refine (PlanarMatching.tensor_partner D E (inr (inr r))).trans ?_
    rw [Sum.map_inr, PlanarMatching.partner_inr_eq]
    rfl

/-- The caps of the juxtaposition on a concatenated row. -/
theorem capSets_append {g g' : ℕ} (a : Fin g → ℕ) (b : Fin g' → ℕ) (h0 : 0 + 0 = 0)
    (hn : petalSize a + petalSize b = petalSize (Fin.append a b))
    (D : PlanarMatching 0 (petalSize a)) (E : PlanarMatching 0 (petalSize b)) :
    rowCaps (Fin.append a b) ((D.tensor E).cast h0 hn) =
      rowCaps a D ∪ axisShift (3 * g) '' rowCaps b E := by
  have hl := petalRow_of_subrow (p := 0) (o := 0) (a := a) (c := Fin.append a b) (Fin.castAdd g')
    (fun j => by simp) (Fin.append_left a b)
    (fun j => by simp [StrandShift.rowOffset_append_castAdd a b j.isLt.le])
    (fun r => Fin.cast hn (Fin.castAdd _ r)) (fun r => by simp)
  have hr := petalRow_of_subrow (p := g) (o := petalSize a) (a := b) (c := Fin.append a b)
    (Fin.natAdd g) (fun j => Fin.val_natAdd ..) (Fin.append_right a b)
    (fun j => by simp [StrandShift.rowOffset_append_natAdd])
    (fun r => Fin.cast hn (Fin.natAdd _ r)) (fun r => by simp)
  obtain ⟨hD, hE⟩ := rowMap_tensor_cast h0 hn D E
  have hx : ∀ r, petalRow (Fin.append a b) (Fin.cast hn (Fin.castAdd _ r)) = petalRow a r :=
    fun r => by rw [(hl r).1]; simp
  have hy : ∀ r, petalRow (Fin.append a b) (Fin.cast hn (Fin.natAdd _ r)) =
      petalRow b r + 3 * g := fun r => (hr r).1
  rw [rowCaps, rowCaps, rowCaps, capSet_sum hn hx hy (-1) 0 hD hE,
    capSet_sum hn hx hy 1 0 (fun r => (hl r).2) fun r => (hr r).2, image_union,
    union_union_union_comm]

/-- Where the caps of a row lie before the change of levels. -/
lemma mem_rowCaps_bounds {g : ℕ} {a : Fin g → ℕ} {D : PlanarMatching 0 (petalSize a)}
    {q : ℝ × ℝ} (hq : q ∈ rowCaps a D) :
    q.1 ∈ Ioo (9 / 5 : ℝ) (3 * g + 6 / 5) ∧ |q.2| ≤ 5 * petalSize a + 9 ∧
      ((∀ k : Fin g, 21 / 20 < |q.1 - petalCentre k|) ∨ 7 ≤ |q.2|) := by
  obtain ⟨ν, i, k, t, ht, hν, hne, rfl⟩ : ∃ (ν : ℝ) (i k : Fin (petalSize a)) (t : ℝ),
      t ∈ Icc (0 : ℝ) 1 ∧ |ν| = 1 ∧ i ≠ k ∧ capCurve (petalRow a) ν i k t = q := by
    rcases hq with hq | hq <;> obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq <;> rw [sub_zero] at ht
    exacts [⟨-1, i, _, t, ht, by simp, (PlanarMatching.rowMap_ne D i).symm, rfl⟩,
      ⟨1, i, _, t, ht, by simp, (PlanarMatching.rowMap_ne _ i).symm, rfl⟩]
  have hrow : ∀ r, petalRow a r ∈ Ioo (9 / 5 : ℝ) (3 * g + 6 / 5) := fun r => by
    refine ⟨?_, (petalRow_clear a r).2.1⟩
    obtain ⟨j, s, l, rfl⟩ := PlanarMatching.exists_petalPlace a r
    have h₁ := legX_mem a j l
    have h₂ : (3 : ℝ) ≤ petalCentre j := by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      simp only [petalCentre]; linarith
    rw [petalRow_place]
    cases s <;> linarith [h₁.1.1, h₁.2.1]
  obtain ⟨X, H, hX, hH, hend, e⟩ : ∃ X H, X ∈ uIcc (petalRow a i) (petalRow a k) ∧
      H ∈ Icc (0 : ℝ) (5 * petalSize a + 9) ∧
      (X = petalRow a i ∨ X = petalRow a k ∨ 7 ≤ H) ∧
      capCurve (petalRow a) ν i k t = (X, ν * H) := by
    have hn0 : (0 : ℝ) ≤ petalSize a := Nat.cast_nonneg _
    by_cases h₁ : t < 1 / 6
    · exact ⟨_, 6 * t, left_mem_uIcc, ⟨by linarith [ht.1], by linarith⟩, .inl rfl,
        (Skein.Encircling.capCurve_cut _ ν i _ (by linarith)).1⟩
    by_cases h₂ : 5 / 6 < t
    · have h := (Skein.Encircling.capCurve_cut (petalRow a) ν i k
        (show 1 - t ≤ 1 / 3 by linarith)).2
      rw [sub_sub_cancel] at h
      exact ⟨_, 6 * (1 - t), right_mem_uIcc, ⟨by linarith [ht.2], by linarith⟩, .inr (.inl rfl), h⟩
    · obtain ⟨c₁, ⟨c₂, c₃⟩, c₄, -⟩ := capCurve_cases (petalRow a) hne
        (t := t) ⟨by linarith, by linarith⟩
      refine ⟨_, _, c₁, ⟨by linarith, by linarith⟩, c₄, ?_⟩
      simp [capCurve]
  rw [e]
  obtain ⟨hX₁, hX₂⟩ := hX
  refine ⟨⟨(lt_min (hrow i).1 (hrow k).1).trans_le hX₁,
      hX₂.trans_lt (max_lt (hrow i).2 (hrow k).2)⟩,
    by rw [abs_mul, hν, one_mul, abs_of_nonneg hH.1]; exact hH.2, ?_⟩
  rcases hend with rfl | rfl | h
  · exact .inl (petalRow_clear a i).2.2
  · exact .inl (petalRow_clear a k).2.2
  · exact .inr (by rw [abs_mul, hν, one_mul]; exact h.trans (le_abs_self _))

/-- A change of levels that keeps the bounds of `n` points keeps the caps in a box clear of the
holes. -/
lemma profile_bounds {g : ℕ} {a : Fin g → ℕ} {D : PlanarMatching 0 (petalSize a)} {N : ℕ}
    (hN : petalSize a ≤ N) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ rowCaps a D) :
    |(1 - θ) * petalProfile (petalSize a) q.2 + θ * petalProfile N q.2| ≤ 3 / 2 ∧
      (!₂[q.1, (1 - θ) * petalProfile (petalSize a) q.2 + θ * petalProfile N q.2, 1 / 2] : Space) ∈
        standardHandlebodyUnion [g] := by
  obtain ⟨⟨hx₁, hx₂⟩, hy, hclear⟩ := mem_rowCaps_bounds hq
  have hb : ∀ n, petalSize a ≤ n → petalProfile n q.2 ∈ Icc (-(3 / 2) : ℝ) (3 / 2) ∧
      (7 ≤ q.2 → 21 / 20 ≤ petalProfile n q.2) ∧
      (q.2 ≤ -7 → petalProfile n q.2 ≤ -(21 / 20)) := fun n hn => by
    obtain ⟨-, -, -, -, -, h7, h7', hM, hM'⟩ := petalProfile_spec n
    have hm := (strictMono_petalProfile n).monotone
    have hn' : (petalSize a : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨y₁, y₂⟩ := abs_le.1 hy
    exact ⟨⟨hM' ▸ hm (by linarith), hM ▸ hm (by linarith)⟩, fun h => h7 ▸ hm h,
      fun h => h7' ▸ hm h⟩
  obtain ⟨⟨u₁, u₂⟩, u₃, u₄⟩ := hb _ le_rfl
  obtain ⟨⟨w₁, w₂⟩, w₃, w₄⟩ := hb _ hN
  obtain ⟨θ₁, θ₂⟩ := hθ
  set y := (1 - θ) * petalProfile (petalSize a) q.2 + θ * petalProfile N q.2
  have hy' : |y| ≤ 3 / 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  refine ⟨hy', mem_handlebody_iff.2 ⟨?_, fun k => ?_, by norm_num, by norm_num⟩⟩
  · nlinarith [sq_abs y, abs_nonneg y, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hsq : ∀ r : ℝ, 21 / 20 ≤ |r| → 1 < r ^ 2 := fun r hr =>
    (one_lt_sq_iff_one_lt_abs r).2 (by linarith)
  rcases hclear with h | h
  · nlinarith [hsq _ (h k).le]
  · rcases le_abs.1 h with h | h
    · nlinarith [hsq y (le_abs.2 (.inl (by nlinarith [u₃ h, w₃ h])))]
    · nlinarith [hsq y (le_abs.2 (.inr (by
        nlinarith [u₄ (by linarith : q.2 ≤ -7), w₄ (by linarith : q.2 ≤ -7)])))]

/-- A family of embeddings of space that keeps a link in the handlebodies joins any two links
given by its ends by an isotopy. -/
theorem isIsotopic_of_spaceFamily {genera : List ℕ} (K : FramedLink (𝓡 3) Space)
    {γ : ℝ → Space → Space}
    (hγ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Space => γ p.1 p.2)
    (hi : ∀ s, Injective (γ s)) (him : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (γ s) x))
    (hU : ∀ s, γ s '' K.image ⊆ standardHandlebodyUnion genera)
    {L L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    (hL : (inSpace L).support = tangentMap (𝓡 3) (𝓡 3) (γ 0) '' K.support)
    (hL' : (inSpace L').support = tangentMap (𝓡 3) (𝓡 3) (γ 1) '' K.support) :
    L.IsIsotopic L' := by
  rcases isEmpty_or_nonempty (standardHandlebodyUnion genera) with h | h
  · refine FramedLink.isIsotopic_of_support_eq ?_
    ext z
    exact isEmptyElim z.proj
  have hΦ := K.isSmoothFamily_map hγ hi him
  have hsupp : ∀ s, (hΦ.member s).support = tangentMap (𝓡 3) (𝓡 3) (γ s) '' K.support :=
    fun s => by
      simp only [FramedLink.support, FramedLink.IsSmoothFamily.member, image_iUnion, ← range_comp]
      rfl
  obtain ⟨Ψ, hΨ, hm⟩ := hΦ.exists_lift
    (j := (Subtype.val : standardHandlebodyUnion genera → Space))
    contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val _) fun s => by
      rw [FramedLink.image, hsupp, image_image, Subtype.range_coe_subtype]
      rintro _ ⟨z, hz, rfl⟩
      exact hU s ⟨z.proj, mem_image_of_mem _ hz, rfl⟩
  have hinj := injective_tangentMap Subtype.val_injective
    (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv
  have e : ∀ (M : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) (s : ℝ),
      (inSpace M).support = tangentMap (𝓡 3) (𝓡 3) (γ s) '' K.support →
        M.IsIsotopic (hΨ.member s) := fun M s hM => by
    refine FramedLink.isIsotopic_of_support_eq (hinj.image_injective ?_)
    rw [hm, hsupp, ← hM, inSpace, FramedLink.support_map]
  exact .trans _ _ _ (e L 0 hL) (.trans _ _ _ hΨ.isIsotopic (.symm _ _ (e L' 1 hL')))

/-- The plane with the levels changed part of the way from one profile to another. -/
def wideMap (n N : ℕ) (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, (1 - θ) * petalProfile n p.2 + θ * petalProfile N p.2)

lemma isPositiveEmbedding_slabMap_wideMap (n N : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (slabMap (wideMap n N θ)) := by
  obtain ⟨h, h', -⟩ := petalProfile_spec n
  obtain ⟨k, k', -⟩ := petalProfile_spec N
  set f : ℝ → ℝ := fun t => (1 - θ) * petalProfile n t + θ * petalProfile N t with hf
  have hfs : ContDiff ℝ ∞ f := (contDiff_const.mul h).add (contDiff_const.mul k)
  have hfd : ∀ t, 0 < deriv f t := fun t => by
    have e : HasDerivAt f ((1 - θ) * deriv (petalProfile n) t + θ * deriv (petalProfile N) t) t :=
      ((h.differentiable (by simp) t).hasDerivAt.const_mul (1 - θ)).add
        ((k.differentiable (by simp) t).hasDerivAt.const_mul θ)
    rw [e.deriv]
    rcases hθ.2.eq_or_lt with rfl | h₁
    · simpa using k' t
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (h' t)) (mul_nonneg hθ.1 (k' t).le)
  exact isPositiveEmbedding_slabMap (G := fun p : ℝ × ℝ => (p.1, f p.2))
    (contDiff_fst.prodMk (hfs.comp contDiff_snd))
    (fun p q e => Prod.ext (congrArg Prod.fst e :)
      ((strictMono_of_deriv_pos hfd).injective (congrArg Prod.snd e :)))
    (det_pos_of_levels hfs hfd)

/-- The net of a row drawn with the levels of a longer row is a link of the handlebody with the
vector of the row. -/
theorem exists_link_wideNet {g : ℕ} (a : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a)) {N : ℕ}
    (hN : petalSize a ≤ N) :
    ∃ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift (profileMap N '' rowCaps a D) ∧
      ∀ {R : Type*} [CommRing R] (A : Rˣ) (δ : R),
        petalVector A δ a (TL.diagram δ D) = SkeinModule.mk _ R A L := by
  obtain ⟨K, hK⟩ := Skein.Encircling.exists_link_capSet Skein.Closure.isPositiveEmbedding_identity
    (strictMono_petalRow a) D (petalNest a)
  set σ : ℝ → ℝ := smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  set γ : ℝ → Space → Space := fun s => slabMap (wideMap (petalSize a) N (σ s)) with hγdef
  have hP : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => wideMap (petalSize a) N (σ p.1) p.2 := by
    have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => σ p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    exact (contDiff_fst.comp contDiff_snd).prodMk
      (((contDiff_const.sub ht).mul
          ((petalProfile_spec (petalSize a)).1.comp (contDiff_snd.comp contDiff_snd))).add
        (ht.mul ((petalProfile_spec N).1.comp (contDiff_snd.comp contDiff_snd))))
  have hγ : ContDiff ℝ ∞ fun p : ℝ × Space => γ p.1 p.2 := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × Space => p.2 i := fun i =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have h := hP.comp (contDiff_fst.prodMk ((hc 0).prodMk (hc 1)))
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [h.fst, h.snd, contDiff_const.add (contDiff_const.mul (hc 2))]
  have hemb := fun s => isPositiveEmbedding_slabMap_wideMap (petalSize a) N (hσ s)
  have hsupp : ∀ s, tangentMap (𝓡 3) (𝓡 3) (γ s) '' K.support =
      framed (𝓡 3) (slabMap id) '' planarLift (wideMap (petalSize a) N (σ s) '' rowCaps a D) :=
    fun s => by
    rw [hK, ← framed_image_planarLift (G := wideMap (petalSize a) N (σ s))
      (hP.comp (contDiff_const.prodMk contDiff_id)), image_image, rowCaps]
    refine image_congr fun q _ => ?_
    show tangentMap (𝓡 3) (𝓡 3) (γ s) (tangentMap (𝓡 3) (𝓡 3) id ⟨q.1, q.2⟩) = _
    rw [tangentMap_id]
    rfl
  have hU : ∀ s, γ s '' K.image ⊆ standardHandlebodyUnion [g] := fun s => by
    rw [FramedLink.image, image_image]
    rintro _ ⟨z, hz, rfl⟩
    have : (tangentMap (𝓡 3) (𝓡 3) (γ s) z).proj ∈ Bundle.TotalSpace.proj ''
        (framed (𝓡 3) (slabMap id) '' planarLift (wideMap (petalSize a) N (σ s) '' rowCaps a D)) :=
      mem_image_of_mem _ (hsupp s ▸ mem_image_of_mem _ hz)
    rw [proj_image_framed_planarLift] at this
    obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := this
    have := (profile_bounds hN (hσ s) hq).2
    simp only [wideMap] at e
    rw [e] at this
    exact this
  have hend : ∀ {t : ℝ} {m : ℕ}, (∀ q, wideMap (petalSize a) N (σ t) q = profileMap m q) →
      tangentMap (𝓡 3) (𝓡 3) (γ t) '' K.support =
        framed (𝓡 3) (slabMap id) '' planarLift (profileMap m '' rowCaps a D) := fun {t m} h => by
    rw [hsupp, image_congr fun q _ => h q]
  have h0 : ∀ q, wideMap (petalSize a) N (σ 0) q = profileMap (petalSize a) q := fun q => by
    simp [wideMap, profileMap, σ]
  have h1 : ∀ q, wideMap (petalSize a) N (σ 1) q = profileMap N q := fun q => by
    simp [wideMap, profileMap, σ]
  obtain ⟨L, hL⟩ := exists_inSpace_eq (genera := [g])
    (K := K.map (hemb 1).2.1 (hemb 1).1.injective fun p => ((hemb 1).bijective_mfderiv p).1)
    (by rw [FramedLink.image_map]; exact hU 1)
  have hL' : (inSpace L).support =
      tangentMap (𝓡 3) (𝓡 3) (γ 1) '' K.support := by rw [hL, FramedLink.support_map]
  refine ⟨L, hL'.trans (hend h1), fun {R} _ A δ => ?_⟩
  obtain ⟨L₀, hL₀⟩ := exists_link_petalNet a D
  rw [petalVector_diagram hL₀]
  exact SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_of_spaceFamily K
    (γ := γ) (by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hγ.contMDiff)
    (fun s => (hemb s).1.injective) (fun s p => ((hemb s).bijective_mfderiv p).1) hU
    (hL₀.trans (hend h0).symm) hL')

end Canon.BHMVPlanar

end
