import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Coordinates
import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.LinkFrames
import Canon.CobordismSingularities.Proofs.Excision.LinkVectors
import Canon.CobordismSingularities.Proofs.Excision.Slices

/-!
# The points and values of products of configurations with a link

Over a point of the moved double with a frame and a point of the double of the link with its
frame lies one value of the product, whose vectors are the sums of the vectors of the link and the
combinations of the moved frame that their times prescribe.

## Main definitions

* `CobordismSingularities.Collar.joinVector`, `linkSumValue`, `wallValue`: the values.
* `CobordismSingularities.Collar.IsProductValue x σ β p v`: `v` is the value of the product at `p`.

## Main results

* `CobordismSingularities.Collar.mem_productStrata_iff`: the strata of the product by values.
* `CobordismSingularities.Collar.isProductValue_iff`: the points of the product by doubles.
* `CobordismSingularities.Collar.IsProductValue.unique`: the value at a point is unique.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision
open HigherBord (ExtSimplex)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X Y : SingularityShape n (k + 1)}

/-- A vector of a link as a vector of the product: its position moved, plus the combination of a
frame that its times prescribe. -/
def joinVector (hn : k < n) (f : Fin n → Ambient n) (e : Ambient n) : Ambient n :=
  (linkEmb (k + 1) k e.1, (0 : Fin n → ℝ)) +
    collarComb hn f (unslots (show k + (n - (k + 1) + 1) = n by omega) e.2)

/-- The value of a product over a frame of the point datum and a frame of the link. -/
def linkSumValue (hn : k < n) (j : Fin (k + 1)) (f : Fin n → Ambient n)
    (w : WithDiscreteTopology (X.Label j.castSucc) × (Fin n → Ambient n)) : ConfigValue X :=
  (WithTopology.toTopology ⊥ ⟨j.castSucc, w.1.ofTopology⟩,
    fun d ↦ joinVector hn (moveFrame k f) (w.2 d))

/-- The value of a product on the moved wall. -/
def wallValue (x : X.Label (Fin.last k).succ) (f : Fin n → Ambient n) : ConfigValue X :=
  (WithTopology.toTopology ⊥ ⟨(Fin.last k).succ, x⟩, moveFrame k f)

/-- The value of a sum has the codimension of the stratum of the link. -/
theorem codim_linkSumValue (hn : k < n) (j : Fin (k + 1)) (f : Fin n → Ambient n)
    (w : WithDiscreteTopology (X.Label j.castSucc) × (Fin n → Ambient n)) :
    codim (linkSumValue hn j f w) = j :=
  rfl

/-- The value on the wall has the greatest codimension. -/
theorem codim_wallValue (x : X.Label (Fin.last k).succ) (f : Fin n → Ambient n) :
    codim (wallValue x f) = k + 1 :=
  rfl

/-- The zero vector gives the zero vector. -/
theorem joinVector_zero (hn : k < n) (f : Fin n → Ambient n) : joinVector hn f 0 = 0 := by
  have h : unslots (show k + (n - (k + 1) + 1) = n by omega) (0 : Fin n → ℝ) = 0 := by
    refine WithLp.ofLp_injective 2 (funext fun q ↦ Fin.lastCases ?_ (fun q ↦ ?_) q) <;>
      simp [unslots]
  rw [joinVector, Prod.snd_zero, h, Prod.fst_zero,
    show linkEmb (k + 1) k 0 = 0 from push_zero (linkCoord_injective k.le_succ)]
  simp [collarComb]

variable {x : X.Label (Fin.last k).succ} {j : Fin (k + 1)}

/-- The points of a link lie in the orthant. -/
theorem fold_of_mem_linkPositions (hx : X.IsLink (Fin.last k) x) {e : ℕ → ℝ}
    (he : e ∈ linkPositions x j) : fold (k - j) e = e := by
  obtain ⟨r, σ, -, hσ⟩ := hx.1.1 j
  obtain ⟨-, -, F, -, -, hG⟩ := hσ 0
  simp only at hG
  obtain ⟨z, hz, rfl⟩ := he
  replace hz : z ∈ Set.range _ := hG ▸ hz
  obtain ⟨q, rfl⟩ := hz
  funext p
  show fold (k - j) (HigherBord.extendZero r q.1.1.1) p = HigherBord.extendZero r q.1.1.1 p
  simp only [fold, HigherBord.extendZero]
  split_ifs with hp hr
  · exact abs_of_nonneg (q.2.2 ⟨p, hr⟩ hp)
  · exact abs_zero
  · rfl
  · rfl

/-- An element of a link over a folded point has the label of the frame there, and is its vector
when it has a basis vector as value. -/
theorem IsLinkFrame.eq_of_mem (hx : X.IsLink (Fin.last k) x) {e : ℕ → ℝ}
    {w : WithDiscreteTopology (X.Label j.castSucc) × (Fin n → Ambient n)}
    (h : IsLinkFrame x j e w)
    {z : StratumGraph n j (X.Label (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))) 0}
    (hz : z ∈ X.link (Fin.last k) x j) (hzx : z.1.1.1 = fold (k - j) e) :
    z.2.proj = w.1 ∧ ∀ (d : Fin n) (hd : (d : ℕ) < n - (j : ℕ)),
      z.2.snd = EuclideanSpace.single (⟨d, hd⟩ : Fin (n - (j : ℕ))) (1 : ℝ) → w.2 d = z.1.2 := by
  obtain ⟨hearly, hinv⟩ := hx.2 j z hz
  have hbox : ((sliceTime n k, z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex 0) ∈
      HigherBord.boxFamily (linkIntervals n k) := by
    rw [mem_linkBox_iff]
    intro d
    unfold sliceTime
    split_ifs <;> norm_num
  have hz' := hinv (sliceTime n k) (fun d hd ↦ by
    have hd' : (d : ℕ) < k := hd
    rw [(hearly d hd).1, sliceTime, if_neg (by omega)]) hbox
  obtain ⟨r, σ, -, hσ⟩ := hx.1.1 j
  obtain ⟨-, -, F, -, hlin, hG⟩ := hσ 0
  simp only at hG
  replace hz' : _ ∈ Set.range _ := hG ▸ hz'
  obtain ⟨q, hq⟩ := hz'
  obtain ⟨a, f, hf⟩ := hlin q.1.1 q.2.1.1 q.2.2
  have hpt : q.1.1.toInf =
      ((fold (k - j) e, sliceTime n k, ExtSimplex.vertex 0) : HigherBord.TotalInf n 0) := by
    refine (congrArg (fun y ↦ y.1.1) hq).trans ?_
    exact Prod.ext hzx (Prod.ext rfl (extSimplex_zero_eq _ _))
  have hzq : F q = z.2 := congrArg Prod.snd hq
  have hsame : ∀ p : cornerBundle (σ 0).M (k - (j : ℕ)), p.1.1.toInf =
      ((fold (k - j) e, sliceTime n k, ExtSimplex.vertex 0) : HigherBord.TotalInf n 0) →
      p.1.1 = q.1.1 := fun p hp ↦ HigherBord.Total.toInf_injective (hp.trans hpt.symm)
  refine ⟨?_, fun d hd hval ↦ ?_⟩
  · obtain ⟨y, hy, hye, hya⟩ := h.1
    replace hy : y ∈ Set.range _ := hG ▸ hy
    obtain ⟨p, rfl⟩ := hy
    rw [← hya, ← hzq, hf q rfl]
    exact (congrArg Bundle.TotalSpace.proj (hf p (hsame p hye))).symm
  · have h2 := h.2 d
    rw [dif_pos hd] at h2
    replace h2 : _ ∈ Set.range _ := hG ▸ h2
    obtain ⟨p, hp⟩ := h2
    have hpq := hsame p (congrArg (fun y ↦ y.1.1) hp)
    have hpF : (F p).snd = (F q).snd := by
      rw [hzq, hval]
      exact congrArg (fun y ↦ y.2.snd) hp
    rw [hf q rfl, hf p hpq] at hpF
    have hvec : p.1.2 = q.1.2 := congrArg Subtype.val (f.injective hpF)
    refine ((congrArg (fun y ↦ y.1.2) hp).symm.trans ?_).trans (congrArg (fun y ↦ y.1.2) hq)
    show (HigherBord.extendZero r p.1.2.1, p.1.2.2) = (HigherBord.extendZero r q.1.2.1, q.1.2.2)
    rw [hvec]

variable {l : ℕ}

/-- **The strata of a product by values.** They are the moved wall and the sums of moved points of
the double with folded points of the link, each with the one value there. -/
theorem mem_productStrata_iff (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    {S : Set (Point n l × ConfigValue Y)} {z : Point n l × ConfigValue X} :
    z ∈ productStrata x S ↔
      (∃ zS ∈ S, codim zS.2 = k + 1 ∧
        z = ((moveFactor k zS).1, wallValue x zS.2.2)) ∨
      ∃ zS ∈ S, codim zS.2 = k ∧ ∃ (j : Fin (k + 1)) (xE : ℕ → ℝ) (w : _),
          fold (k - (j : ℕ)) xE = xE ∧ IsLinkFrame x j xE w ∧
        z = (((linkEmb (k + 1) k xE + collarMove k zS.1.1.1, zS.1.1.2), zS.1.2),
          linkSumValue hn j zS.2.2 w) := by
  constructor
  · rintro (⟨hl, zS, hS, hc, h⟩ | ⟨_, ⟨zS, ⟨hS, hc⟩, rfl⟩, j, zE, hE, h₁, h₂, h₃⟩)
    · refine Or.inl ⟨zS, hS, hc, Prod.ext (congrArg Prod.fst h :) (Prod.ext ?_
        (congrArg Prod.snd h :))⟩
      exact (WithTopology.toTopology_ofTopology _ z.2.1).symm.trans
        (congrArg (WithTopology.toTopology ⊥) hl)
    · have hpos : zE.1.1.1 ∈ linkPositions x j := ⟨zE, hE, rfl⟩
      have hfold := fold_of_mem_linkPositions hx hpos
      obtain ⟨w, hw, -⟩ := exists_isLinkFrame hx (hfold.symm ▸ hpos)
      refine Or.inr ⟨zS, hS, hc, j, _, w, hfold, hw, Prod.ext h₁ (Prod.ext ?_ (funext fun d ↦ ?_))⟩
      · refine (WithTopology.toTopology_ofTopology _ z.2.1).symm.trans ?_
        rw [h₂, (hw.eq_of_mem hx hE hfold.symm).1]
        rfl
      · show z.2.2 d = joinVector hn _ (w.2 d)
        have hd' := h₃ d
        split_ifs at hd' with hd
        · obtain ⟨zE', hE', hx', hval, u, hu, he⟩ :=
            (isLinkVector_iff hn x j _ _ ⟨d, hd⟩ _).1 hd'
          rw [he, (hw.eq_of_mem hx hE' ((congrArg Prod.fst hx').trans hfold.symm)).2 d hd hval,
            joinVector, hu, unslots_slots]
          rfl
        · rw [hd', hw.eq_zero (not_lt.1 hd), joinVector_zero]
  · rintro (⟨zS, hS, hc, rfl⟩ | ⟨zS, hS, hc, j, xE, w, hfold, hw, rfl⟩)
    · exact Or.inl ⟨rfl, zS, hS, hc, rfl⟩
    · obtain ⟨zE, hE, hpt, hlab⟩ := hw.1
      have hzx : zE.1.1.1 = xE := (congrArg Prod.fst hpt).trans hfold
      refine Or.inr ⟨_, ⟨zS, ⟨hS, hc⟩, rfl⟩, j, zE, hE, ?_, ?_, fun d ↦ ?_⟩
      · rw [hzx]
        rfl
      · show (⟨j.castSucc, w.1.ofTopology⟩ : Σ i, X.Label i) = _
        rw [← hlab]
      · split_ifs with hd
        · have h2 := hw.2 d
          rw [dif_pos hd] at h2
          refine (isLinkVector_iff hn x j _ _ ⟨d, hd⟩ _).2 ⟨_, h2, hpt.symm, rfl, _, ?_, rfl⟩
          refine (slots_unslots (show k + (n - (k + 1) + 1) = n by omega) _ fun i hi ↦ ?_).symm
          exact ((hx.2 j _ h2).1 i hi).2
        · show joinVector hn _ (w.2 d) = 0
          rw [hw.eq_zero (not_lt.1 hd), joinVector_zero]

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

open CobordismLow

/-- The point of the double of the point datum below a point of a product. -/
def collarPoint (k : ℕ) (p : Point n a.len) : Point n a.len :=
  ((collarBack k (coordPart n p.1.1), p.1.2), p.2)

/-- `v` is the value at `p` of the product of a part with the link at `x`: the first coordinates
of `p` are a stand-in for its stratum, and its folded point has this value among the strata of the
product. -/
def IsProductValue (x : X.Label (Fin.last k).succ)
    (σ : StructuredFamily (fieldStructure (configType Y)) m K a) (β : Fin m) (p : Point n a.len)
    (v : ConfigValue X) : Prop :=
  IsStandIn n (codim v) p.1.1 ∧
    (((foldedCoord p.1.1 v, p.1.2), p.2), v) ∈ productStrata x (strata σ β)

variable {σ : StructuredFamily (fieldStructure (configType Y)) m K a} {β : Fin m}

/-- A stratum of a part consists of the folded points of its double, with their values. -/
theorem mem_strata_codim_iff (h : IsConfigPart σ β) {i : ℕ} (hi : i ≤ n)
    {z : Point n a.len × ConfigValue Y} :
    z ∈ strata σ β ∧ codim z.2 = i ↔ ∃ (p : Point n a.len) (hp : p ∈ doublePart σ β i),
      z = (((fold (k + 1 - i) p.1.1, p.1.2), p.2),
        doubleValue σ i ⟨p, σ.family.mem_total_of_mem_part hp⟩) := by
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hc⟩
    obtain ⟨hd, hv⟩ := h.place_dropPoint hi hq hc
    refine ⟨dropPoint q, hd, Prod.ext ?_ hv.symm⟩
    show (((fold (k + 1 - codim _) (coordPart n q.1.1), q.1.2), q.2) : Point n a.len) = _
    rw [hc]
    rfl
  · rintro ⟨p, hp, rfl⟩
    have hc := h.codim_place hp
    refine ⟨⟨placePoint i p, hp, Prod.ext ?_ rfl⟩, hc⟩
    show _ = (((fold (k + 1 - codim (doubleValue σ i
      ⟨p, σ.family.mem_total_of_mem_part hp⟩)) (coordPart n (placeCoord n i p.1.1)), p.1.2), p.2) :
        Point n a.len)
    rw [hc, coordPart_placeCoord]

/-- Points of a double with the same folded coordinates have the same value. -/
theorem exists_mem_doublePart_of_fold (h : IsConfigPart σ β) {i : ℕ} (hi : i ≤ n)
    {p p' : Point n a.len} (hp : p ∈ doublePart σ β i) (ht : p'.1.2 = p.1.2) (hs : p'.2 = p.2)
    (hf : fold (k + 1 - i) p'.1.1 = fold (k + 1 - i) p.1.1) :
    ∃ hp' : p' ∈ doublePart σ β i,
      doubleValue σ i ⟨p', σ.family.mem_total_of_mem_part hp'⟩ =
        doubleValue σ i ⟨p, σ.family.mem_total_of_mem_part hp⟩ := by
  have hc : codim (value σ ⟨_, σ.family.mem_total_of_mem_part hp⟩) = i := h.codim_place hp
  obtain ⟨h', hv⟩ := h.invariant ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp
    (placeCoord n i p'.1.1) (hc.symm ▸ isStandIn_placeCoord hi _)
    (by
      simp only [foldedCoord, hc]
      simp only [placePoint, coordPart_placeCoord, hf])
  obtain ⟨⟨y, t⟩, s⟩ := p'
  obtain rfl : t = p.1.2 := ht
  obtain rfl : s = p.2 := hs
  exact ⟨h', hv⟩

/-- **The points of a product by doubles.** A point of the moved wall, or a point whose collar
part lies in the double and whose link part lies in the double of the link; the value is given by
the frames at these two points. -/
theorem isProductValue_iff (hn : k < n) (hx : X.IsLink (Fin.last k) x) (h : IsConfigPart σ β)
    {p : Point n a.len} {v : ConfigValue X} :
    IsProductValue x σ β p v ↔
      (IsStandIn n (k + 1) p.1.1 ∧ linkBack k (coordPart n p.1.1) = 0 ∧
        ∃ hp : collarPoint k p ∈ doublePart σ β (k + 1),
          v = wallValue x (doubleValue σ (k + 1) ⟨_, σ.family.mem_total_of_mem_part hp⟩).2) ∨
      ∃ (j : Fin (k + 1))
        (w : WithDiscreteTopology (X.Label j.castSucc) × (Fin n → Ambient n)),
        IsStandIn n j p.1.1 ∧ IsLinkFrame x j (linkBack k (coordPart n p.1.1)) w ∧
        ∃ hp : collarPoint k p ∈ doublePart σ β k,
          v = linkSumValue hn j
            (doubleValue σ k ⟨_, σ.family.mem_total_of_mem_part hp⟩).2 w := by
  set c := coordPart n p.1.1 with hc
  have hzero : linkEmb (k + 1) k 0 = 0 := push_zero (linkCoord_injective k.le_succ)
  constructor
  · rintro ⟨hstand, hz⟩
    rcases (mem_productStrata_iff hn hx).1 hz with
      ⟨zS, hS, hcod, he⟩ | ⟨zS, hS, hcod, j, xE, w, hfold, hw, he⟩
    · obtain ⟨q, hq, rfl⟩ := (mem_strata_codim_iff h (by omega)).1 ⟨hS, hcod⟩
      obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
      obtain rfl : v = _ := he₂
      rw [codim_wallValue] at hstand
      simp only [Prod.ext_iff, foldedCoord, codim_wallValue, moveFactor, Nat.sub_self] at he₁
      have hcq : c = collarMove k q.1.1 := by
        have h0 : ∀ u : ℕ → ℝ, fold 0 u = u := fun u ↦ funext fun r ↦ if_neg (Nat.not_lt_zero r)
        simpa only [h0] using he₁.1.1
      have hsupp : ∀ r ∉ stratumCoords (k + 1) k, q.1.1 r = 0 := fun r hr ↦
        h.doublePart_support hq fun hr' ↦ hr (by
          rcases hr' with h' | ⟨h', hd⟩
          · omega
          · exact Or.inr ⟨h', (pow_dvd_pow 2 k.le_succ).trans hd⟩)
      refine Or.inl ⟨hstand, ?_, ?_⟩
      · have h0 := linkBack_collarMove_add (k := k) q.1.1 0
        rw [hzero, add_zero] at h0
        exact (congrArg (linkBack k) hcq).trans h0
      · have hpq : collarPoint k p = q := by
          refine Prod.ext (Prod.ext ?_ he₁.1.2) he₁.2
          show collarBack k c = q.1.1
          rw [hcq, collarBack_collarMove hsupp]
        refine ⟨hpq ▸ hq, ?_⟩
        simp only [hpq]
    · obtain ⟨q, hq, rfl⟩ := (mem_strata_codim_iff h (by omega)).1 ⟨hS, hcod⟩
      obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
      obtain rfl : v = _ := he₂
      rw [codim_linkSumValue] at hstand
      simp only [Prod.ext_iff, foldedCoord, codim_linkSumValue, Nat.add_sub_cancel_left] at he₁
      have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
      have hsupp : ∀ r ∉ stratumCoords (k + 1) k, fold 1 q.1.1 r = 0 := fun r hr ↦ by
        simp [fold, h.doublePart_support hq hr]
      have hcq : fold (k + 1 - j) c = collarMove k (fold 1 q.1.1) + linkEmb (k + 1) k xE := by
        rw [add_comm (collarMove k _)]
        exact he₁.1.1
      have hlink : fold (k - j) (linkBack k c) = xE := by
        rw [← linkBack_fold, hcq, linkBack_collarMove_add]
      have hcol : fold 1 (collarBack k c) = fold 1 q.1.1 := by
        rw [← collarBack_fold hj, hcq, collarBack_collarMove_add hsupp]
      refine Or.inr ⟨j, w, hstand, ?_, ?_⟩
      · unfold IsLinkFrame at hw ⊢
        rwa [hlink, ← hfold]
      · obtain ⟨hp, hv⟩ := exists_mem_doublePart_of_fold h (by omega) hq (p' := collarPoint k p)
          he₁.1.2 he₁.2 (by rw [Nat.add_sub_cancel_left]; exact hcol)
        exact ⟨hp, by rw [hv]⟩
  · rintro (⟨hstand, hlink, hp, rfl⟩ | ⟨j, w, hstand, hw, hp, rfl⟩)
    · refine ⟨hstand, (mem_productStrata_iff hn hx).2 (Or.inl ⟨_,
        ((mem_strata_codim_iff h (by omega)).2 ⟨_, hp, rfl⟩).1, h.codim_place hp, ?_⟩)⟩
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
      show fold (k + 1 - codim (wallValue x _)) c = collarMove k (fold (k + 1 - (k + 1)) _)
      rw [codim_wallValue, Nat.sub_self]
      have := collarMove_collarBack_add (k := k) c
      rw [hlink, hzero, add_zero] at this
      funext r
      simp only [fold, Nat.not_lt_zero, if_false]
      exact congrFun this.symm r
    · have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
      refine ⟨hstand, (mem_productStrata_iff hn hx).2 (Or.inr ⟨_,
        ((mem_strata_codim_iff h (by omega)).2 ⟨_, hp, rfl⟩).1, h.codim_place hp,
        j, fold (k - j) (linkBack k c), w, fold_of_mem_linkPositions hx hw.fold_mem, ?_, ?_⟩)⟩
      · unfold IsLinkFrame at hw ⊢
        rwa [fold_of_mem_linkPositions hx (IsLinkFrame.fold_mem (e := linkBack k c) hw)]
      · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
        show fold (k + 1 - codim (linkSumValue hn j _ w)) c = _ + collarMove k (fold (k + 1 - k) _)
        rw [codim_linkSumValue, Nat.add_sub_cancel_left]
        conv_lhs => rw [← collarMove_collarBack_add (k := k) c]
        rw [fold_collarMove_add hj fun r hr ↦ collarBack_eq_zero c hr, add_comm]
        rfl

/-- The value of a product at a point is unique. -/
theorem IsProductValue.unique (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) {p : Point n a.len} {v v' : ConfigValue X}
    (hv : IsProductValue x σ β p v) (hv' : IsProductValue x σ β p v') : v = v' := by
  rcases (isProductValue_iff hn hx h).1 hv with
    ⟨hs, -, hp, rfl⟩ | ⟨j, w, hs, hw, hp, rfl⟩ <;>
  rcases (isProductValue_iff hn hx h).1 hv' with
    ⟨hs', -, hp', rfl⟩ | ⟨j', w', hs', hw', hp', rfl⟩
  · rfl
  · have := Nat.cast_injective (R := ℝ) (hs.tag.symm.trans hs'.tag)
    omega
  · have := Nat.cast_injective (R := ℝ) (hs.tag.symm.trans hs'.tag)
    omega
  · obtain rfl : j = j' := Fin.ext (Nat.cast_injective (R := ℝ) (hs.tag.symm.trans hs'.tag))
    rw [hw.unique hx hw']

end CobordismSingularities.Collar
