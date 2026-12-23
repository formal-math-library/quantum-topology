/-
Complexes of two signed points.
-/
import Canon.DefectTQFT.Bord.Spheres
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres
import Canon.Lemmas.DefectTQFT.Bord.SphereCone
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres

/-!
# Signed pairs of points

In dimension `n` a complex of shift `n` consists of signed points. It is a signed pair with the
strata `Λ` if it has one point of each sign `σ`, in the stratum `Λ σ`. These are the spheres of
dimension zero. The links of the vertices of a circle are such pairs, and so are the spheres around
surfaces, which are thereby classified by the regions of the negative and of the positive point.

## Main results

* `DefectTQFT.StratifiedComplex.IsSignedPair.equivalent`: signed pairs with the same strata are
  isomorphic.
* `DefectTQFT.StratifiedComplex.IsSignedPair.of_equivalent`
* `DefectTQFT.StratifiedComplex.exists_isSignedPair_iff`: the spheres of dimension zero.
* `DefectTQFT.StratifiedComplex.exists_equivalent_twoPointSphere`: the spheres around surfaces.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

section Points

variable {n : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L n} {Λ : ℤˣ → Σ i, L i}

/-- The complex has exactly one point of each sign `σ`, and it lies in the stratum `Λ σ`. -/
def IsSignedPair (P : StratifiedComplex L n) (Λ : ℤˣ → Σ i, L i) : Prop :=
  ∀ σ, ∃ v, P.label {v} = some (Λ σ) ∧ P.orient {v} = σ ∧
    ∀ w ∈ P.vertices, P.orient {w} = σ → w = v

/-- In shift `n` every simplex is a vertex that is top in a stratum of index `n`. -/
theorem eq_singleton_of_label {s : Finset ℕ} {x : Σ i, L i} (h : P.label s = some x) :
    (∃ v ∈ P.vertices, s = {v}) ∧ x.1 = Fin.last n ∧ P.IsTop s := by
  have h1 := card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (Option.isSome_iff_exists.2 ⟨x, h⟩)))
  have h2 := P.card_le h
  have h3 := x.1.is_le
  obtain ⟨v, rfl⟩ := card_eq_one.1 (by omega : s.card = 1)
  refine ⟨⟨v, Option.isSome_iff_exists.2 ⟨x, h⟩, rfl⟩, Fin.ext ?_, x, h, ?_⟩ <;>
    simp only [card_singleton] at h2 ⊢
  · rw [Fin.val_last]
    omega
  · omega

/-- Corresponding points of isomorphic complexes of shift `n` have one label and one sign. -/
theorem Iso.exists_vertex (e : Iso P Q) {v : ℕ} (hv : v ∈ P.vertices) :
    ∃ w ∈ Q.vertices, Q.label {w} = P.label {v} ∧ Q.orient {w} = P.orient {v} ∧
      ∀ x : P.Space, x.1 = Pi.single v 1 → (e.toHomeomorph x).1 = Pi.single w 1 := by
  have hx : (Pi.single v 1 : ℕ → ℝ) ∈ P.points := mem_points_of_mem_faces (s := {v}) hv
    (fun u => by rcases eq_or_ne u v with rfl | h <;> simp [*])
    (fun u hu => Pi.single_eq_of_ne (by simpa using hu) _) (by simp)
  let x : P.Space := ⟨_, hx⟩
  have hs : P.support x.1 = {v} := by
    ext u
    rw [← P.ne_zero_iff_mem_support x u]
    simp [x, Pi.single_apply]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (e.toHomeomorph x).2.2.2.1)
  obtain ⟨⟨w, hw, hsw⟩, -, hQ⟩ := eq_singleton_of_label hy
  have hxw := eq_single_of_support_subset_singleton _ hsw.le
  refine ⟨w, hw, ?_, ?_, fun z hz => ?_⟩
  · have := e.labelAt_eq x
    rwa [labelAt, labelAt, hsw, hs] at this
  · obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hv
    have h := e.orientation_eq {v} {w} 1 (card_singleton v) (card_singleton w) (fun _ => x)
      (eq_singleton_of_label hy').2.2 (hsw ▸ hQ) (fun _ => hs.le) (fun _ => hsw.le)
      (fun u hu => ⟨x, by simp [(by simpa using hu.2 : u 0 = 1)],
        by simp [(by simpa using hu.2 : u 0 = 1)]⟩)
      (by simp [frameDet, x]) (by simp [frameDet, hxw])
    rcases Int.units_eq_one_or (P.orient {v}) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Q.orient {w}) with h2 | h2 <;>
      first | exact h2.trans h1.symm | norm_num [h1, h2, frameDet, x, hxw] at h
  · obtain rfl : z = x := Subtype.ext hz
    exact hxw

/-- The stratum of a point of a signed pair is given by its sign. -/
theorem IsSignedPair.label_eq (h : IsSignedPair P Λ) {v : ℕ} (hv : v ∈ P.vertices) :
    P.label {v} = some (Λ (P.orient {v})) := by
  obtain ⟨w, hw, -, huniq⟩ := h (P.orient {v})
  obtain rfl := huniq v hv rfl
  exact hw

/-- Reversing the orientations exchanges the points of a signed pair. -/
theorem IsSignedPair.reverse (h : IsSignedPair P Λ) : IsSignedPair P.reverse fun σ => Λ (-σ) := by
  have ho : ∀ {w x}, P.label {w} = some x → P.reverse.orient {w} = -P.orient {w} := fun hx =>
    if_pos (eq_singleton_of_label hx).2.2
  intro σ
  obtain ⟨v, hv, hvo, hu⟩ := h (-σ)
  refine ⟨v, hv, (ho hv).trans (by rw [hvo, neg_neg]), fun w hw hwo => hu w hw ?_⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hw
  rw [← hwo, ho hx, neg_neg]

/-- Signed pairs are carried along isomorphisms. -/
theorem IsSignedPair.of_equivalent (h : IsSignedPair P Λ) (he : Equivalent P Q) :
    IsSignedPair Q Λ := by
  obtain ⟨e⟩ := he
  intro σ
  obtain ⟨v, hvl, hvo, huniq⟩ := h σ
  obtain ⟨w, hw, hwl, hwo, hmap⟩ := e.exists_vertex (v := v) (Option.isSome_iff_exists.2 ⟨_, hvl⟩)
  refine ⟨w, hwl.trans hvl, hwo.trans hvo, fun u hu huo => ?_⟩
  obtain ⟨u', hu', -, hu'o, hmap'⟩ := e.symm.exists_vertex hu
  obtain rfl := huniq u' hu' (hu'o.trans huo)
  have hmem : ∀ {R : StratifiedComplex L n} {a : ℕ}, a ∈ R.vertices →
      (Pi.single a 1 : ℕ → ℝ) ∈ R.points := fun {R a} ha =>
    mem_points_of_mem_faces (s := {a}) ha
      (fun b => by rcases eq_or_ne b a with rfl | hb <;> simp [*])
      (fun b hb => Pi.single_eq_of_ne (by simpa using hb) _) (by simp)
  have h1 := hmap' ⟨_, hmem hu⟩ rfl
  have h2 := hmap (e.toHomeomorph.symm ⟨_, hmem hu⟩) h1
  rw [Homeomorph.apply_symm_apply] at h2
  by_contra hne
  have := congrFun h2 u
  simp [Pi.single_eq_of_ne hne] at this

/-- Signed pairs with the same strata are isomorphic. -/
theorem IsSignedPair.equivalent (h : IsSignedPair P Λ) (h' : IsSignedPair Q Λ) :
    Equivalent P Q := by
  have key : ∀ {R : StratifiedComplex L n}, IsSignedPair R Λ →
      ∃ a b, a ≠ b ∧ (∀ s, (R.label s).isSome ↔ s = {a} ∨ s = {b}) ∧
        R.label {a} = some (Λ 1) ∧ R.label {b} = some (Λ (-1)) ∧
        R.orient {a} = 1 ∧ R.orient {b} = -1 := by
    intro R hR
    obtain ⟨a, hal, hao, ha⟩ := hR 1
    obtain ⟨b, hbl, hbo, hb⟩ := hR (-1)
    refine ⟨a, b, fun hab => ?_, fun s => ⟨fun hs => ?_, ?_⟩, hal, hbl, hao, hbo⟩
    · rw [hab, hbo] at hao
      exact absurd hao (by decide)
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨⟨v, hv, rfl⟩, -, -⟩ := eq_singleton_of_label hx
      rcases Int.units_eq_one_or (R.orient {v}) with h1 | h1
      · exact Or.inl (by rw [ha v hv h1])
      · exact Or.inr (by rw [hb v hv h1])
    · rintro (rfl | rfl) <;> simp [hal, hbl]
  obtain ⟨a, b, hab, hs, hal, hbl, hao, hbo⟩ := key h
  obtain ⟨a', b', hab', hs', hal', hbl', hao', hbo'⟩ := key h'
  exact equivalent_of_twoPoints hab hab' hs hs' (hal'.trans hal.symm) (hbl'.trans hbl.symm)
    (hao'.trans hao.symm) (hbo'.trans hbo.symm)

/-- The link of a point of a region is a pair of points in that region. -/
theorem isSignedPair_joinSphere_region (u : L (Fin.last n)) (o : ℤˣ) :
    IsSignedPair (joinSphere n ⟨Fin.last n, u⟩ o (empty L (n + 1))) fun _ => ⟨Fin.last n, u⟩ := by
  intro σ
  have h0 : joinLabel n ⟨Fin.last n, u⟩ (empty L (n + 1)) {0} = some ⟨Fin.last n, u⟩ := by
    simp [joinLabel, evenPart, oddPart, Finset.filter_singleton, Finset.ssubset_iff_subset_ne]
    decide
  have h2 : joinLabel n ⟨Fin.last n, u⟩ (empty L (n + 1)) {2} = some ⟨Fin.last n, u⟩ := by
    simp [joinLabel, evenPart, oddPart, Finset.filter_singleton, Finset.ssubset_iff_subset_ne]
    decide
  have ho : (joinSphere n ⟨Fin.last n, u⟩ o (empty L (n + 1))).orient {0} = -o ∧
      (joinSphere n ⟨Fin.last n, u⟩ o (empty L (n + 1))).orient {2} = o := by
    constructor <;>
      simp [joinSphere, topOrient, h0, h2, evenPart, oddPart, shuffleSign,
        Finset.filter_singleton, show range 2 = {0, 1} from rfl, Nat.add_comm 1 n]
    rcases Int.units_eq_one_or o with rfl | rfl <;> decide
  have hv : ∀ w ∈ (joinSphere n ⟨Fin.last n, u⟩ o (empty L (n + 1))).vertices,
      w = 0 ∨ w = 2 := fun w hw => by
    rcases Nat.mod_two_eq_zero_or_one w with h | h
    · have h1 : w / 2 < 2 := by
        by_contra h1
        simp [vertices, mem_faces, joinSphere, joinLabel, evenPart, Finset.filter_singleton, h,
          Finset.ssubset_iff_subset_ne, h1] at hw
      omega
    · simp [vertices, mem_faces, joinSphere, joinLabel, evenPart, oddPart, empty,
        Finset.filter_singleton, h] at hw
  rcases show σ = o ∨ σ = -o by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or o with rfl | rfl <;>
      simp with rfl | rfl
  · refine ⟨2, h2, ho.2, fun w hw hwo => ?_⟩
    rcases hv w hw with rfl | rfl
    · rw [ho.1] at hwo
      exact absurd hwo (by rcases Int.units_eq_one_or σ with h | h <;> simp [h])
    · rfl
  · refine ⟨0, h0, ho.1, fun w hw hwo => ?_⟩
    rcases hv w hw with rfl | rfl
    · rfl
    · rw [ho.2] at hwo
      exact absurd hwo (by rcases Int.units_eq_one_or o with h | h <;> simp [h])

/-- The link of a point of a wall consists of the two points around the wall, with their signs
multiplied by minus that of the point. -/
theorem IsSignedPair.joinSphere {L : Fin (n + 2) → Type u} {P : StratifiedComplex L (n + 1)}
    {Λ : ℤˣ → Σ i, L i} (h : IsSignedPair P Λ) (y : L (Fin.last n).castSucc) (o : ℤˣ) :
    IsSignedPair (StratifiedComplex.joinSphere (n + 1) ⟨(Fin.last n).castSucc, y⟩ o P)
      fun σ => Λ (-(o * σ)) := by
  intro σ
  obtain ⟨v, hvl, hvo, huniq⟩ := h (-(o * σ))
  have hl : ∀ w, (StratifiedComplex.joinSphere (n + 1) ⟨(Fin.last n).castSucc, y⟩ o P).label
      {2 * w + 1} = P.label {w} := by
    intro w
    simp [StratifiedComplex.joinSphere, joinLabel, evenPart, oddPart, Finset.filter_singleton,
      Nat.add_mod, Finset.ssubset_iff_subset_ne, show (2 * w + 1) / 2 = w by omega,
      eq_comm (a := (∅ : Finset ℕ))]
  have ho : ∀ w ∈ P.vertices,
      (StratifiedComplex.joinSphere (n + 1) ⟨(Fin.last n).castSucc, y⟩ o P).orient {2 * w + 1} =
        -(o * P.orient {w}) := by
    intro w hw
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hw
    have hx' := (hl w).trans hx
    have htop := (eq_singleton_of_label hx').2.2
    simp only [IsTop] at htop
    simp only [StratifiedComplex.joinSphere] at htop ⊢
    simp only [topOrient]
    rw [if_pos htop]
    simp [evenPart, oddPart, shuffleSign, Finset.filter_singleton, Nat.add_mod,
      show (2 * w + 1) / 2 = w by omega]
  refine ⟨2 * v + 1, (hl v).trans hvl, ?_, fun w hw hwo => ?_⟩
  · rw [ho v (Option.isSome_iff_exists.2 ⟨_, hvl⟩), hvo, mul_neg, neg_neg, ← mul_assoc,
      Int.units_mul_self, one_mul]
  · obtain ⟨k, rfl⟩ : ∃ k, w = 2 * k + 1 := by
      by_contra hk
      push Not at hk
      have : w % 2 = 0 := by
        by_contra h2
        exact hk (w / 2) (by omega)
      simp [vertices, mem_faces, StratifiedComplex.joinSphere, joinLabel, evenPart, oddPart,
        Finset.filter_singleton, this, Finset.ssubset_iff_subset_ne] at hw
    have hk : k ∈ P.vertices := by
      rw [vertices, Set.mem_ofPred_eq, mem_faces, ← hl k]
      exact hw
    rw [ho k hk] at hwo
    rw [huniq k hk (by rw [← hwo, mul_neg, neg_neg, ← mul_assoc, Int.units_mul_self, one_mul])]

/-- The spheres of dimension zero are the pairs of a negative and a positive point. -/
theorem exists_isSignedPair_iff : (∃ o, Equivalent P.underlying (StratifiedComplex.joinSphere n
      ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} n) (n + 1)))) ↔
    ∃ u : ℤˣ → L (Fin.last n), IsSignedPair P fun σ => ⟨Fin.last n, u σ⟩ := by
  have hv : ∀ w, w ∈ P.underlying.vertices ↔ w ∈ P.vertices := fun w => by
    simp [vertices, mem_faces, underlying]
  have hor : ∀ w ∈ P.vertices, P.underlying.orient {w} = P.orient {w} := fun w hw => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hw
    simp only [underlying, topOrient]
    rw [if_pos ⟨⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩, by simp [hx], by simp [Nat.add_comm]⟩]
  constructor
  · rintro ⟨o, he⟩
    have hU := (isSignedPair_joinSphere_region (L := bulkLabels.{u} n) ⟨⟨⟩, rfl⟩ o).of_equivalent
      (equivalence_equivalent.symm he)
    have hP : ∀ σ, ∃ (u : L (Fin.last n)) (v : ℕ), P.label {v} = some ⟨Fin.last n, u⟩ ∧
        P.orient {v} = σ ∧ ∀ w ∈ P.vertices, P.orient {w} = σ → w = v := by
      intro σ
      obtain ⟨v, hvl, hvo, huniq⟩ := hU σ
      obtain ⟨⟨i, z⟩, hx, -⟩ := Option.map_eq_some_iff.1 hvl
      obtain rfl : i = Fin.last n := (eq_singleton_of_label hx).2.1
      exact ⟨z, v, hx, (hor v (Option.isSome_iff_exists.2 ⟨_, hx⟩)).symm.trans hvo,
        fun w hw hwo => huniq w ((hv w).2 hw) ((hor w hw).trans hwo)⟩
    choose u hu using hP
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    refine ⟨1, IsSignedPair.equivalent (fun σ => ?_)
      (isSignedPair_joinSphere_region (L := bulkLabels.{u} n) ⟨⟨⟩, rfl⟩ 1)⟩
    obtain ⟨v, hvl, hvo, huniq⟩ := hu σ
    exact ⟨v, by simp [underlying, hvl], (hor v (Option.isSome_iff_exists.2 ⟨_, hvl⟩)).trans hvo,
      fun w hw hwo => huniq w ((hv w).1 hw) ((hor w ((hv w).1 hw)).symm.trans hwo)⟩

end Points

variable {L : Fin 4 → Type u} {P Q : StratifiedComplex L 3} {Λ Λ' : ℤˣ → Σ i, L i}

/-- The sphere around a surface is the pair of its two regions, the first one negative. -/
theorem isSignedPair_twoPointSphere (a b : L 3) :
    IsSignedPair (twoPointSphere a b) (fun σ => ⟨3, if σ = 1 then b else a⟩) := by
  intro σ
  have hv : ∀ w ∈ (twoPointSphere a b).vertices, w = 0 ∨ w = 1 := fun w hw => by
    by_contra h
    push Not at h
    simp [vertices, mem_faces, twoPointSphere, h.1, h.2] at hw
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine ⟨1, by simp [twoPointSphere], by simp [twoPointSphere], fun w hw ho => ?_⟩
    rcases hv w hw with rfl | rfl
    · simp [twoPointSphere] at ho
    · rfl
  · refine ⟨0, by simp [twoPointSphere], by simp [twoPointSphere], fun w hw ho => ?_⟩
    rcases hv w hw with rfl | rfl
    · rfl
    · simp [twoPointSphere] at ho

/-- A decorated sphere around a surface is the pair of a negative and a positive point in two
regions. -/
theorem exists_equivalent_twoPointSphere
    {adj : ∀ i : Fin 3, L i.castSucc → ℤˣ → Class L (i + 1)} {S : StratifiedComplex L 3}
    (h : IsDefectSphere adj (i := 2) S) : ∃ a b, Equivalent S (twoPointSphere a b) := by
  obtain ⟨u, hu⟩ := exists_isSignedPair_iff.1 h.2
  refine ⟨u (-1), u 1, hu.equivalent ?_⟩
  convert isSignedPair_twoPointSphere (u (-1)) (u 1) using 2 with σ
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

end DefectTQFT.StratifiedComplex

end
