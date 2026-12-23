/-
Planar surfaces with wells, and wells inside them.
-/
import Canon.Lemmas.CircleCore.Geometry.Annulus
import Canon.Lemmas.CircleCore.Geometry.Surfaces

/-!
# Wells in wells

Over a disc of the plane a planar surface can have a well, a paraboloid that meets some level in
the circle round the disc. Further wells can be dug below its wells. So surfaces from given discs up
to the bounding circle exist, and below such a surface, or several of them in different colours,
there are surfaces from smaller discs.

## Main definitions

* `AdditionalLemmas.CircleCore.DiscFamily m`: disjoint discs in `m` colours in the bounding disc.
* `AdditionalLemmas.CircleCore.DiscFamily.circles`: the circles round them, as closed curves.
* `AdditionalLemmas.CircleCore.DiscFamily.IsOver`: surfaces from these circles up to the bounding circle.

## Main results

* `AdditionalLemmas.CircleCore.DiscFamily.exists_isOver`: they exist.
* `AdditionalLemmas.CircleCore.DiscFamily.exists_isOver_slide`: for a single disc there is one that is an
  identity up to a path.
* `AdditionalLemmas.CircleCore.DiscFamily.exists_raise`: surfaces on top of each other.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion Set

open scoped ContDiff Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open Discs

section Dig

variable {D E : Finset ((ℝ × ℝ) × ℝ × ℝ)} {a b : ℝ} {h : ℝ × ℝ → ℝ}

/-- The discs in `D` are disjoint, with a margin. -/
def IsApart (D : Finset ((ℝ × ℝ) × ℝ × ℝ)) : Prop :=
  ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → ∀ q, discHeight d q < 7 / 4 → 7 / 4 ≤ discHeight d' q

/-- The discs in `D` lie in discs of `E`, with a margin. -/
def IsInside (D E : Finset ((ℝ × ℝ) × ℝ × ℝ)) : Prop :=
  ∀ d ∈ D, ∃ e ∈ E, ∀ q, discHeight d q < 7 / 4 → discHeight e q ≤ -1 / 8

theorem IsInside.region_subset {D E : Finset ((ℝ × ℝ) × ℝ × ℝ)} (h : IsInside D E) :
    region (D : Set ((ℝ × ℝ) × ℝ × ℝ)) ⊆ region (E : Set ((ℝ × ℝ) × ℝ × ℝ)) := by
  rintro q ⟨d, hd, hq⟩
  obtain ⟨e, he, h⟩ := h d hd
  exact ⟨e, he, (h q (hq.trans (by norm_num))).trans_lt (by norm_num)⟩

theorem isAbove_of_isInside {D D' E E' : Finset ((ℝ × ℝ) × ℝ × ℝ)} (h : IsInside D E)
    (h' : IsInside D' E') : IsAbove (E : Set ((ℝ × ℝ) × ℝ × ℝ)) E' →
      IsAbove (D : Set ((ℝ × ℝ) × ℝ × ℝ)) D' :=
  fun ⟨c, c', hc, h₁, h₂⟩ => ⟨c, c', hc, fun q hq => h₁ q (h.region_subset hq),
    fun q hq => h₂ q (h'.region_subset hq)⟩

theorem isLeftOf_of_isInside {D D' E E' : Finset ((ℝ × ℝ) × ℝ × ℝ)} (h : IsInside D E)
    (h' : IsInside D' E') : IsLeftOf (E : Set ((ℝ × ℝ) × ℝ × ℝ)) E' →
      IsLeftOf (D : Set ((ℝ × ℝ) × ℝ × ℝ)) D' :=
  fun ⟨c, c', hc, h₁, h₂⟩ => ⟨c, c', hc, fun q hq => h₁ q (h.region_subset hq),
    fun q hq => h₂ q (h'.region_subset hq)⟩

/-- **Surfaces with wells**: over each disc in `D` the surface is a paraboloid, which meets the
level `a` in the circle round the disc, and elsewhere it is higher. -/
structure HasWells (D : Finset ((ℝ × ℝ) × ℝ × ℝ)) (a : ℝ) (h : ℝ × ℝ → ℝ) : Prop where
  eq {d q} : d ∈ D → discHeight d q ≤ 9 / 8 → h q = discHeight d q + a
  above {q} : (∀ d ∈ D, 9 / 8 ≤ discHeight d q) → a + 1 < h q

theorem HasWells.isCut (H : HasWells D a h) :
    IsCut (fun d : (D : Set ((ℝ × ℝ) × ℝ × ℝ)) => discHeight d.1) a h where
  near _ h₁ := H.eq (Subtype.prop _) h₁.le
  below h₀ := by linarith [H.eq (Subtype.prop _) (h₀.trans (by norm_num))]
  above h₁ := H.above fun d hd => h₁ ⟨d, hd⟩

/-- The wells are not deep. -/
theorem HasWells.lt (H : HasWells E b h) (hE : ∀ e ∈ E, 0 < e.1.1 ∧ 0 < e.1.2)
    (hab : a + 7 / 4 ≤ b) (q : ℝ × ℝ) : a + 1 < h q := by
  by_cases hq : ∃ e ∈ E, discHeight e q < 9 / 8
  · obtain ⟨e, he, hq⟩ := hq
    rw [H.eq he hq.le]
    linarith [neg_half_le_discHeight ⟨(hE e he).1.le, (hE e he).2.le⟩ q]
  · push Not at hq
    linarith [H.above hq]

/-- The surface `h` with wells in the discs `D` at the level `a`. -/
def dig (h : ℝ × ℝ → ℝ) (D : Finset ((ℝ × ℝ) × ℝ × ℝ)) (a : ℝ) : ℝ × ℝ → ℝ :=
  fillHoles h (fun d : D => discHeight d.1) (fun d : D => discHeight d.1) a

theorem contDiff_dig (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (dig h D a) :=
  contDiff_fillHoles hh (fun d => contDiff_discHeight d.1) fun d => contDiff_discHeight d.1

theorem IsApart.pairwise (hD : IsApart D) : Pairwise fun d d' : D => ∀ q,
    discHeight d.1 q < 7 / 4 → 7 / 4 ≤ discHeight d'.1 q :=
  fun d d' h => hD d.1 d.2 d'.1 d'.2 fun e => h (Subtype.ext e)

/-- Outside the wells nothing changes. -/
theorem dig_of_le {q : ℝ × ℝ} (hq : ∀ d ∈ D, 7 / 4 ≤ discHeight d q) : dig h D a q = h q :=
  fillHoles_of_le fun d => hq d.1 d.2

theorem dig_of_lt (hD : IsApart D) {d : (ℝ × ℝ) × ℝ × ℝ} (hd : d ∈ D) {q : ℝ × ℝ}
    (hq : discHeight d q < 7 / 4) : dig h D a q =
      h q + Real.smoothTransition (7 / 2 - 2 * discHeight d q) * (discHeight d q + a - h q) :=
  fillHoles_of_lt (g := fun d : D => discHeight d.1) hD.pairwise (i := ⟨d, hd⟩) hq

theorem hasWells_dig (hD : IsApart D) (hh : ∀ q, a + 1 < h q) : HasWells D a (dig h D a) where
  eq {d q} hd hq := fillHoles_of_le_of_pairwise (g := fun d : D => discHeight d.1) hD.pairwise
    (i := ⟨d, hd⟩) (hq.trans (by norm_num))
  above {q} hq := by
    by_cases H : ∀ d ∈ D, 7 / 4 ≤ discHeight d q
    · rw [dig_of_le H]
      exact hh q
    · push Not at H
      obtain ⟨d, hd, hd'⟩ := H
      exact lt_fillHoles (g := fun d : D => discHeight d.1) hD.pairwise (i := ⟨d, hd⟩) hd' (hh q)
        (by linarith [hq d hd])

/-- Wells below the given circles do not change them. -/
theorem isCut_dig {κ : Type*} {e : κ → ℝ × ℝ → ℝ} (hD : IsApart D)
    (he : Pairwise fun i j => ∀ q, e i q < 7 / 4 → 7 / 4 ≤ e j q)
    (hDe : ∀ d ∈ D, ∃ i, ∀ q, discHeight d q < 7 / 4 → e i q ≤ -1 / 8) (hh : IsCut e b h)
    (hab : a + 7 / 4 ≤ b) : IsCut e b (dig h D a) := by
  refine hh.fillHoles (g := fun d : D => discHeight d.1) hD.pairwise (fun d q hq => ?_)
    fun d q hq => by linarith
  obtain ⟨i, hi⟩ := hDe d.1 d.2
  refine ⟨⟨i, hi q hq⟩, fun j hj => ?_⟩
  have hij : i ≠ j := fun e => by
    subst e
    linarith [hi q hq]
  linarith [he hij q (by linarith [hi q hq])]

theorem HasWells.isCut_dig (H : HasWells E b h) (hE : IsApart E) (hD : IsApart D)
    (hDE : IsInside D E) (hab : a + 7 / 4 ≤ b) :
    IsCut (fun e : (E : Set ((ℝ × ℝ) × ℝ × ℝ)) => discHeight e.1) b (dig h D a) :=
  CircleCore.isCut_dig hD (fun _ _ h => hE.pairwise h) (fun d hd =>
    have ⟨e, he, he'⟩ := hDE d hd
    ⟨⟨e, he⟩, he'⟩) H.isCut hab

/-- The wells in `D` change a surface only near them. -/
theorem dig_congr {D' : Finset ((ℝ × ℝ) × ℝ × ℝ)} {h' : ℝ × ℝ → ℝ} (hD' : IsApart D')
    (hDD' : D ⊆ D') {q : ℝ × ℝ} (hq : ∀ d ∈ D', discHeight d q < 7 / 4 → d ∈ D)
    (hh : h q = h' q) : dig h D a q = dig h' D' a q := by
  have hD : IsApart D := fun d hd d' hd' => hD' d (hDD' hd) d' (hDD' hd')
  by_cases H : ∃ d ∈ D, discHeight d q < 7 / 4
  · obtain ⟨d, hd, hd'⟩ := H
    rw [dig_of_lt hD hd hd', dig_of_lt hD' (hDD' hd) hd', hh]
  · push Not at H
    rw [dig_of_le H, dig_of_le fun d hd => ?_, hh]
    by_contra! hd'
    exact (H d (hq d hd hd')).not_gt hd'

/-- Outside the larger discs a surface is high. -/
theorem HasWells.lt_dig (H : HasWells E b h) (hDE : IsInside D E) {q : ℝ × ℝ}
    (hq : ∀ e ∈ E, 9 / 8 ≤ discHeight e q) : b + 1 < dig h D a q := by
  rw [dig_of_le fun d hd => ?_]
  · exact H.above hq
  · by_contra! hd'
    obtain ⟨e, he, he'⟩ := hDE d hd
    linarith [hq e he, he' q hd']

end Dig

/-- **Disjoint discs in `m` colours** in the bounding disc, with a margin. -/
@[ext]
structure DiscFamily (m : ℕ) where
  /-- The discs of a colour. -/
  discs : Fin m → Finset ((ℝ × ℝ) × ℝ × ℝ)
  pos {β d} : d ∈ discs β → 0 < d.1.1 ∧ 0 < d.1.2
  apart {β β' d d'} : d ∈ discs β → d' ∈ discs β' → (β = β' → d ≠ d') → ∀ q,
    discHeight d q < 7 / 4 → 7 / 4 ≤ discHeight d' q
  inside {β d} : d ∈ discs β → ∀ q, discHeight d q < 7 / 4 → circleHeight q < -1 / 8

namespace DiscFamily

variable {m m' : ℕ} (F G : DiscFamily m) {a b : ℝ}

/-- New names for the colours. -/
def fold (γ : Fin m → Fin (m' + 1)) : DiscFamily m' where
  discs j := (Finset.univ.filter fun β => γ β = j.succ).biUnion F.discs
  apart {j j' d d'} hd hd' h := by
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hd hd'
    obtain ⟨β, hβ, hd⟩ := hd
    obtain ⟨β', hβ', hd'⟩ := hd'
    exact F.apart hd hd' fun e => h (Fin.succ_injective _ (hβ.symm.trans (e ▸ hβ')))
  pos {j d} hd := by
    obtain ⟨β, -, hd⟩ := Finset.mem_biUnion.1 hd
    exact F.pos hd
  inside {j d} hd := by
    obtain ⟨β, -, hd⟩ := Finset.mem_biUnion.1 hd
    exact F.inside hd

theorem mem_fold {γ : Fin m → Fin (m' + 1)} {j d} :
    d ∈ (F.fold γ).discs j ↔ ∃ β, γ β = j.succ ∧ d ∈ F.discs β := by
  simp [fold]

theorem fold_fold {m'' : ℕ} (γ : Fin m → Fin (m' + 1)) (γ' : Fin m' → Fin (m'' + 1)) :
    (F.fold γ).fold γ' = F.fold fun β => (Fin.cases 0 γ' (γ β) : Fin (m'' + 1)) := by
  refine DiscFamily.ext (funext fun j => Finset.ext fun d => ?_)
  simp only [mem_fold]
  constructor
  · rintro ⟨i, hi, β, hβ, hd⟩
    exact ⟨β, by simpa [hβ] using hi, hd⟩
  · rintro ⟨β, hβ, hd⟩
    obtain h | ⟨i, h⟩ := (γ β).eq_zero_or_eq_succ
    · rw [h] at hβ
      exact (Fin.succ_ne_zero j hβ.symm).elim
    · rw [h] at hβ
      exact ⟨i, hβ, β, h, hd⟩

/-- A colour on its own. -/
theorem fold_single {γ : Fin m → Fin 2} {β : Fin m} (hγ : ∀ β', γ β' = 1 ↔ β' = β) :
    (F.fold γ).discs 0 = F.discs β := by
  ext d
  rw [mem_fold]
  exact ⟨fun ⟨β', h, hd⟩ => (hγ β').1 h ▸ hd, fun hd => ⟨β, (hγ β).2 rfl, hd⟩⟩

theorem isApart (β) : IsApart (F.discs β) := fun _ hd _ hd' h => F.apart hd hd' fun _ => h

/-- Discs of different colours are disjoint. -/
theorem eq_of_mem_region {β β' : Fin m} {q : ℝ × ℝ} (hq : q ∈ region (F.discs β))
    (hq' : q ∈ region (F.discs β')) : β = β' := by
  obtain ⟨d, hd, h⟩ := hq
  obtain ⟨d', hd', h'⟩ := hq'
  by_contra hβ
  linarith [F.apart hd hd' (fun e => (hβ e).elim) q (by linarith)]

theorem circleHeight_lt_of_mem_region {β : Fin m} {q : ℝ × ℝ} (hq : q ∈ region (F.discs β)) :
    circleHeight q < 9 / 8 := by
  obtain ⟨d, hd, h⟩ := hq
  linarith [F.inside hd q (by linarith)]

/-- The circles round the discs, at one level. -/
@[simps]
def one (a : ℝ) : Circles m 0 where
  discs β _ := F.discs β
  level _ := a
  mono := monotone_const
  inside := F.circleHeight_lt_of_mem_region
  disjoint := F.eq_of_mem_region

theorem isHeight_one (a : ℝ) :
    (F.one a).IsHeight fun β => dig (fun _ => a + 2) (F.discs β) a :=
  ⟨fun _ => contDiff_dig contDiff_const,
    fun β _ => (hasWells_dig (a := a) (F.isApart β) fun _ => by linarith).isCut⟩

/-- The circles round the discs, as closed curves. -/
def circles (a : ℝ) : (Bord m 0).Obj :=
  (F.one a).bordism _ (F.isHeight_one a)

/-- **Closed curves are determined by their discs.** -/
theorem bordism_eq_circles {T : Circles m 0} {h : Fin m → ℝ × ℝ → ℝ} (H : T.IsHeight h)
    (hT : ∀ β, T.discs β 0 = F.discs β) (ha : T.level 0 = a) : T.bordism h H = F.circles a := by
  refine Circles.bordism_congr _ _ (funext fun j => ?_) fun β q t h₀ h₁ => ?_
  · obtain rfl := Fin.fin_one_eq_zero j
    exact ha
  · have h₂ := (H.isCut β 0).eq_iff (q := q) h₀.le h₁.le
    have h₃ := ((F.isHeight_one a).isCut β 0).eq_iff (q := q) (ha.ge.trans h₀.le)
      (h₁.le.trans_eq (congrArg (· + 1) ha))
    rw [h₂, h₃, hT, ha]
    rfl

/-- Changes of colours of closed curves. -/
theorem fold_circles (γ : Fin m → Fin (m' + 1)) :
    objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) (F.circles a) = (F.fold γ).circles a := by
  refine Circles.fold_bordism _ _ γ rfl fun j q t h₀ h₁ => ?_
  have key {m : ℕ} (F : DiscFamily m) (β : Fin m) :
      dig (fun _ => a + 2) (F.discs β) a q = t ↔ ∃ d ∈ F.discs β, discHeight d q + a = t :=
    (((F.isHeight_one a).isCut β (0 : Fin 1)).eq_iff h₀.le h₁.le).trans
      ⟨fun ⟨d, hd⟩ => ⟨d.1, d.2, hd⟩, fun ⟨d, hd, h⟩ => ⟨⟨d, hd⟩, h⟩⟩
  simp only [key, mem_fold]
  exact ⟨fun ⟨d, ⟨β, hβ, hd⟩, h⟩ => ⟨β, hβ, d, hd, h⟩, fun ⟨β, hβ, d, hd, h⟩ => ⟨d, ⟨β, hβ, hd⟩, h⟩⟩

/-- The circles round the discs at two levels. -/
@[simps]
def two (hab : a + 7 / 4 ≤ b) : Circles m 1 where
  discs β := ![F.discs β, G.discs β]
  level := ![a, b]
  mono := Fin.monotone_iff_le_succ.2 fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    exact (by linarith : a ≤ b)
  inside {β j q} hq := by
    fin_cases j
    · exact F.circleHeight_lt_of_mem_region hq
    · exact G.circleHeight_lt_of_mem_region hq
  disjoint {β β' j q} hq hq' := by
    fin_cases j
    · exact F.eq_of_mem_region hq hq'
    · exact G.eq_of_mem_region hq hq'

variable {F G} {h : Fin m → ℝ × ℝ → ℝ}

theorem isHeight_two (hFG : ∀ β, IsInside (F.discs β) (G.discs β)) (hab : a + 7 / 4 ≤ b)
    (hh : ∀ β, ContDiff ℝ ∞ (h β)) (H : ∀ β, HasWells (G.discs β) b (h β)) :
    (F.two G hab).IsHeight fun β => dig (h β) (F.discs β) a where
  contDiff β := contDiff_dig (hh β)
  isCut β j := by
    fin_cases j
    · exact (hasWells_dig (F.isApart β) ((H β).lt (fun _ => G.pos) hab)).isCut
    · exact (H β).isCut_dig (G.isApart β) (F.isApart β) (hFG β) hab

/-- **The union of surfaces of several colours**: a surface with all their wells. -/
theorem fold_two (hFG : ∀ β, IsInside (F.discs β) (G.discs β)) (hab : a + 7 / 4 ≤ b)
    (hh : ∀ β, ContDiff ℝ ∞ (h β)) (H : ∀ β, HasWells (G.discs β) b (h β))
    (γ : Fin m → Fin (m' + 1)) {h' : Fin m' → ℝ × ℝ → ℝ}
    (hFG' : ∀ β, IsInside ((F.fold γ).discs β) ((G.fold γ).discs β))
    (hh' : ∀ β, ContDiff ℝ ∞ (h' β)) (H' : ∀ β, HasWells ((G.fold γ).discs β) b (h' β)) :
    objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _))
      ((F.two G hab).bordism _ (isHeight_two hFG hab hh H)) =
        ((F.fold γ).two (G.fold γ) hab).bordism _
          (isHeight_two hFG' hab hh' H') := by
  refine Circles.fold_bordism _ _ γ rfl fun j q t h₀ h₁ => ?_
  change t < b + 1 at h₁
  -- over a disc of the upper level both surfaces are the same
  have key {β e} (hβ : γ β = j.succ) (he : e ∈ G.discs β) (hq : discHeight e q < 9 / 8) :
      dig (h β) (F.discs β) a q = dig (h' j) ((F.fold γ).discs j) a q := by
    refine dig_congr ((F.fold γ).isApart j) (fun d hd => F.mem_fold.2 ⟨β, hβ, hd⟩)
      (fun d hd hd' => ?_) (((H β).eq he hq.le).trans
        ((H' j).eq (G.mem_fold.2 ⟨β, hβ, he⟩) hq.le).symm)
    obtain ⟨β', -, hd⟩ := F.mem_fold.1 hd
    obtain ⟨e', he', h₂⟩ := hFG β' d hd
    by_cases hβ' : β' = β
    · exact hβ' ▸ hd
    · linarith [G.apart he' he (fun e => (hβ' e).elim) q (by linarith [h₂ q hd']), h₂ q hd']
  constructor
  · intro ht
    obtain ⟨e, he, hq⟩ : ∃ e ∈ (G.fold γ).discs j, discHeight e q < 9 / 8 := by
      by_contra! hq
      exact ((H' j).lt_dig (hFG' j) hq).not_gt (ht.trans_lt h₁)
    obtain ⟨β, hβ, he⟩ := G.mem_fold.1 he
    exact ⟨β, hβ, (key hβ he hq).trans ht⟩
  · rintro ⟨β, hβ, ht⟩
    obtain ⟨e, he, hq⟩ : ∃ e ∈ G.discs β, discHeight e q < 9 / 8 := by
      by_contra! hq
      exact ((H β).lt_dig (hFG β) hq).not_gt (ht.trans_lt h₁)
    exact (key hβ he hq).symm.trans ht

section Tower

variable (F G : DiscFamily 1) {h : ℝ × ℝ → ℝ}

/-- The circles round the discs at two levels, and the bounding circle. -/
@[simps]
def tower (hab : a + 7 / 4 ≤ b) (hb : b ≤ 0) : Circles 1 2 where
  discs _ := ![F.discs 0, G.discs 0, {((64, 64), 0, 1 / 2)}]
  level := ![a, b, 0]
  mono := Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i
    · exact (by linarith : a ≤ b)
    · exact hb
  inside {β j q} hq := by
    fin_cases j
    · exact F.circleHeight_lt_of_mem_region hq
    · exact G.circleHeight_lt_of_mem_region hq
    · obtain ⟨_, rfl, hd⟩ := hq
      rwa [circleHeight_eq_discHeight]
  disjoint _ _ := Subsingleton.elim _ _

variable {F G}

/-- Wells in the bounding disc, far below it, do not change the bounding circle. -/
theorem isCut_zero_dig (h₀ : IsCut (fun _ : Unit => circleHeight) 0 h) (ha : a + 7 / 4 ≤ 0) :
    IsCut (fun _ : Unit => circleHeight) 0 (dig h (F.discs 0) a) :=
  isCut_dig (F.isApart 0) (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    (fun _ hd => ⟨(), fun q hq => (F.inside hd q hq).le⟩) h₀ ha

theorem isHeight_tower (hFG : IsInside (F.discs 0) (G.discs 0)) (hab : a + 7 / 4 ≤ b)
    (hb : b ≤ 0) (hh : ContDiff ℝ ∞ h) (H : HasWells (G.discs 0) b h)
    (h₀ : IsCut (fun _ : Unit => circleHeight) 0 h) :
    (F.tower G hab hb).IsHeight fun _ => dig h (F.discs 0) a where
  contDiff _ := contDiff_dig hh
  isCut β j := by
    fin_cases j
    · exact (hasWells_dig (F.isApart 0) (H.lt (fun _ => G.pos) hab)).isCut
    · exact H.isCut_dig (G.isApart 0) (F.isApart 0) hFG hab
    · have h₁ := isCut_zero_dig (F := F) (a := a) h₀ (by linarith)
      rw [circleHeight_eq_discHeight] at h₁
      exact h₁.of_surjective (φ := fun _ => ⟨_, rfl⟩) fun ⟨_, rfl⟩ => ⟨(), rfl⟩

/-- The surface `Z` runs from the circles round the discs of `F` at the level `a` up to the bounding
circle, with a well over each disc. -/
structure IsOver (Z : SurfaceFamily 0) (F : DiscFamily 1) (a : ℝ) : Prop where
  discs : Z.discs = F.discs 0
  level : Z.level = a
  hasWells : HasWells (F.discs 0) a (Z.height 0)

/-- The lower end of a surface. -/
theorem IsOver.face_one {Z : SurfaceFamily 0} (H : IsOver Z F a) :
    objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) Z.bordism = F.circles a := by
  have hZ : ∀ q ∈ region Z.discs, circleHeight q < 9 / 8 := by
    rw [H.discs]
    exact fun q => F.circleHeight_lt_of_mem_region
  rw [SurfaceFamily.bordism_eq hZ, Circles.map_bordism]
  refine F.bordism_eq_circles _ (fun β => ?_) H.level
  obtain rfl := Fin.fin_one_eq_zero β
  exact H.discs

/-- **Surfaces on top of each other**: below a surface up to the bounding circle there is another
one, from smaller discs. -/
theorem exists_tower {Z : SurfaceFamily 0} (H : IsOver Z G b)
    (hFG : IsInside (F.discs 0) (G.discs 0)) (hab : a + 7 / 4 ≤ b) :
    ∃ (k : (Bord 1 2).Obj) (Z' : SurfaceFamily 0), IsOver Z' F a ∧
      objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 2)) k =
        (F.two G hab).bordism _ (isHeight_two (Fin.forall_fin_one.2 hFG) hab
          (fun _ => Z.contDiff 0) (Fin.forall_fin_one.2 H.hasWells)) ∧
      objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) k = Z'.bordism ∧
      objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) k = Z.bordism ∧
      ∀ i : Fin 2, objMap (gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)) k ∈
        (unitCells (PBordFrGamma 3 3) _ _).obj _ := by
  have hb : b ≤ 0 := H.level ▸ Z.level_nonpos
  have h₁ := isHeight_tower hFG hab hb (Z.contDiff 0) H.hasWells (Z.isCut_zero 0)
  have h₂ : HasWells (F.discs 0) a (dig (Z.height 0) (F.discs 0) a) :=
    hasWells_dig (F.isApart 0) (H.hasWells.lt (fun _ => G.pos) hab)
  let Z' : SurfaceFamily 0 := .ofHeights (fun _ => contDiff_dig (Z.contDiff 0)) (fun _ => h₂.isCut)
    (fun _ => isCut_zero_dig (Z.isCut_zero 0) (by linarith)) (by linarith : a ≤ 0)
  refine ⟨(F.tower G hab hb).bordism _ h₁, Z', ⟨rfl, rfl, h₂⟩, ?_, ?_, ?_,
    Circles.side_cell_mem_unitCells fun _ => h₁⟩
  · rw [Circles.map_bordism]
    refine Circles.bordism_congr _ _ (funext fun j => ?_) fun β _ _ _ _ => ?_
    · fin_cases j <;> rfl
    · rw [Subsingleton.elim β 0]
  · rw [SurfaceFamily.bordism_eq (Z := Z') fun q => F.circleHeight_lt_of_mem_region (β := 0),
      Circles.map_bordism]
    refine Circles.bordism_congr _ _ (funext fun j => ?_) fun β _ _ _ _ => Iff.rfl
    fin_cases j <;> rfl
  · rw [SurfaceFamily.bordism_eq (H.discs ▸ fun q => G.circleHeight_lt_of_mem_region),
      Circles.map_bordism]
    refine Circles.bordism_congr _ _ (funext fun j => ?_) fun β q t ht _ => ?_
    · fin_cases j
      · exact H.level.symm
      · rfl
    by_cases hq : ∀ d ∈ F.discs 0, 7 / 4 ≤ discHeight d q
    · rw [dig_of_le hq]
    · push Not at hq
      obtain ⟨d, hd, hq⟩ := hq
      obtain ⟨e, he, he'⟩ := hFG d hd
      have h₃ := (H.hasWells.isCut_dig (a := a) (G.isApart 0) (F.isApart 0) hFG hab).below
        (i := ⟨e, he⟩) (he' q hq)
      have h₄ := H.hasWells.isCut.below (i := ⟨e, he⟩) (he' q hq)
      exact iff_of_false (h₃.trans ht).ne (h₄.trans ht).ne

/-- There are surfaces from any discs up to the bounding circle. -/
theorem exists_isOver (F : DiscFamily 1) (ha : a + 7 / 4 ≤ 0) : ∃ Z, IsOver Z F a := by
  have h₀ : IsCut (fun _ : Unit => circleHeight) 0 circleHeight := by
    simpa using isCut_self circleHeight 0
  have h₁ (q) : a + 1 < circleHeight q := by
    unfold circleHeight
    nlinarith [sq_nonneg q.1, sq_nonneg (q.2 - 1 / 2)]
  have H := hasWells_dig (F.isApart 0) h₁
  exact ⟨.ofHeights (fun _ => contDiff_dig contDiff_circleHeight) (fun _ => H.isCut)
    (fun _ => isCut_zero_dig h₀ ha) (by linarith : a ≤ 0), rfl, rfl, H⟩

/-- **Annuli**: from a single disc there is a surface up to the bounding circle that is an identity
up to a path, if the disc is far enough down. -/
theorem exists_isOver_slide {F : DiscFamily 1} {d : (ℝ × ℝ) × ℝ × ℝ} (hF : F.discs 0 = {d}) :
    ∃ A : ℝ, ∀ a ≤ A, ∃ Z, IsOver Z F a ∧ ∃ γ : SSet.Edge Z.bordism
      (objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.σ 0)) circle),
        ∀ i : Fin 2, ((gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ γ.edge ∈
          (unitCells (PBordFrGamma 3 3) _ _).obj _ := by
  have hd : d ∈ F.discs 0 := hF ▸ Finset.mem_singleton_self d
  have hS (q) (hq : discHeight d q ≤ 9 / 8) : discHeight ((64, 64), 0, 1 / 2) q < -1 / 8 := by
    rw [← circleHeight_eq_discHeight]
    exact F.inside hd q (by linarith)
  obtain ⟨A, hA⟩ := exists_annulus (F.pos hd) (E := ((64, 64), 0, 1 / 2)) (by norm_num) hS
  refine ⟨min (-A) 0, fun a ha => ?_⟩
  have ha' : a ≤ 0 := ha.trans (min_le_right _ _)
  obtain ⟨h, hh, h₁, h₂, h₃, h₄⟩ := hA a 0 (by linarith [min_le_left (-A) 0])
  rw [← circleHeight_eq_discHeight] at h₃
  have H : HasWells (F.discs 0) a h := by
    rw [hF]
    exact ⟨fun he => Finset.mem_singleton.1 he ▸ h₁ _, fun he => h₂.above fun _ => he d (by simp)⟩
  have hF' (q) := F.circleHeight_lt_of_mem_region (β := 0) (q := q)
  let Z : SurfaceFamily 0 := .ofHeights (fun _ => hh) (fun _ => H.isCut) (fun _ => h₃) ha'
  obtain ⟨γ, hγ⟩ := Circles.exists_slide (isHeight_endCircles ha' hF' hh H.isCut h₃) fun _ => h₄
  have e := SurfaceFamily.bordism_eq (Z := Z) hF'
  exact ⟨Z, ⟨rfl, rfl, H⟩, SSet.Edge.mk γ.edge (γ.src_eq.trans e.symm)
    (γ.tgt_eq.trans (congrArg _ ((congrArg _ e.symm).trans Z.face_zero))), hγ⟩

end Tower

/-- **Surfaces on top of each other, in several colours**: the surfaces `Z γ` up to the bounding
circle begin at the discs of `G` in the colours with `γ β = 1`. Below them lie surfaces `u` in all
colours, from the discs of `F`. -/
theorem exists_raise {F G : DiscFamily m} (hFG : ∀ β, IsInside (F.discs β) (G.discs β))
    (hab : a + 7 / 4 ≤ b) {Z : (Fin m → Fin 2) → SurfaceFamily 0}
    (hZ : ∀ γ, IsOver (Z γ) (G.fold γ) b) : ∃ u : (Bord m 1).Obj,
      objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) u = F.circles a ∧
      objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) u = G.circles b ∧
      (∀ i : Fin 2, objMap (gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)) u ∈
        (unitCells (PBordFrGamma 3 3) _ _).obj _) ∧
      ∀ γ : Fin m → Fin 2, ∃ (k : (Bord 1 2).Obj) (Z' : SurfaceFamily 0), IsOver Z' (F.fold γ) a ∧
        objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 2)) k =
          objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) u ∧
        objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) k = Z'.bordism ∧
        objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) k = (Z γ).bordism ∧
        ∀ i : Fin 2, objMap (gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)) k ∈
          (unitCells (PBordFrGamma 3 3) _ _).obj _ := by
  let one (β : Fin m) (β' : Fin m) : Fin 2 := if β' = β then 1 else 0
  have hG (β) : (G.fold (one β)).discs 0 = G.discs β := by
    ext d
    simp [mem_fold, one]
  have hh (β) := (Z (one β)).contDiff 0
  have h₁ (β) : HasWells (G.discs β) b ((Z (one β)).height 0) := hG β ▸ (hZ (one β)).hasWells
  have H := isHeight_two hFG hab hh h₁
  have hFG' (γ : Fin m → Fin 2) : IsInside ((F.fold γ).discs 0) ((G.fold γ).discs 0) := by
    intro d hd
    obtain ⟨β, hβ, hd⟩ := F.mem_fold.1 hd
    obtain ⟨e, he, h⟩ := hFG β d hd
    exact ⟨e, G.mem_fold.2 ⟨β, hβ, he⟩, h⟩
  refine ⟨(F.two G hab).bordism _ H, ?_, ?_,
    Circles.side_cell_mem_unitCells fun _ => H, fun γ => ?_⟩
  · rw [Circles.map_bordism]
    exact F.bordism_eq_circles _ (fun _ => rfl) rfl
  · rw [Circles.map_bordism]
    exact G.bordism_eq_circles _ (fun _ => rfl) rfl
  · obtain ⟨k, Z', hZ', h₂, h⟩ := exists_tower (hZ γ) (hFG' γ) hab
    exact ⟨k, Z', hZ', h₂.trans (fold_two hFG hab hh h₁ γ (Fin.forall_fin_one.2 (hFG' γ))
      (fun _ => (Z γ).contDiff 0) (Fin.forall_fin_one.2 (hZ γ).hasWells)).symm, h⟩

end DiscFamily

end AdditionalLemmas.CircleCore

end
