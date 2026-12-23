/-
The defect data spanned by an orbifold datum.
-/
import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.Bord.MapLabel
import Canon.Lemmas.DefectTQFT.Orbifold.DualParts

/-!
# The defect data spanned by an orbifold datum

The compatibility of an orbifold datum says that the spheres around its labels carry its labels
only.  So its labels, with the adjacency maps cut down to them, are defect data.

## Main results

* `DefectTQFT.OrbifoldDatum.uses_of_class`: the spheres around labels of a datum use its labels.
* `DefectTQFT.OrbifoldDatum.restrictedData`: the defect data of its labels.
-/

noncomputable section

open Finset CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u w

variable {n : ℕ} {D : DefectData.{u} n}

/-- The stratum label `x` is one of the labels in the tuple `A`. -/
def OrbifoldLabels.Uses (A : OrbifoldLabels D) (x : Σ i, D.Label i) : Prop :=
  x = ⟨0, A.pos⟩ ∨ x = ⟨0, A.neg⟩ ∨ ∃ j : Fin n, x = ⟨j.succ, A.label j⟩

namespace OrbifoldLabels

variable (A : OrbifoldLabels D)

/-- The labels of a decorated dual are labels of the tuple. -/
theorem uses_stratum (p : ℕ) (ε : ℤˣ) : A.Uses (A.stratum p ε) := by
  unfold stratum
  split_ifs
  exacts [Or.inr (Or.inr ⟨_, rfl⟩), Or.inl rfl, Or.inl rfl, Or.inr (Or.inl rfl)]

/-- A simplex of the boundary of the top simplex is a point of the dual with its stratum. -/
theorem label_sphereComplex {s : Finset (Fin (n + 2))} (hs : s.Nonempty) (hn : s.card ≤ n + 1)
    (ε : ℤˣ) : (A.sphereComplex ε).label {barycentreNumber s} =
      some (A.stratum s.card (simplexBoundaryOrientation n ε (s.sort (· ≤ ·)))) := by
  have hc : chainOf (n + 2) {barycentreNumber s} = {s} := by
    rw [chainOf, image_singleton, vertexSetOf_barycentreNumber]
  have hd : dualCell ({s} : Finset (Finset (Fin (n + 2)))) = s := by simp [dualCell]
  obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
    by_contra h
    push Not at h
    simp [eq_univ_of_forall h] at hn
  have hnum : IsNumberedChain (simplexBoundaryBall n Finset.univ) {barycentreNumber s} := by
    refine ⟨fun m hm => ?_, hc ▸ ⟨singleton_nonempty s, fun t ht => ?_, ?_⟩⟩
    · rw [mem_singleton.1 hm, vertexSetOf_barycentreNumber]
    · rw [mem_singleton.1 ht]
      exact ⟨hs, i, mem_univ i, hi⟩
    · simp [IsChain]
  refine (if_pos ⟨hnum, fun t ht => ?_⟩).trans ?_
  · rw [hc, hd]
  · rw [hc, mem_singleton] at ht
    subst ht
    omega

/-- Every label of the tuple is that of a point of one of the two duals. -/
theorem exists_label_sphereComplex {x : Σ i, D.Label i} (hx : A.Uses x) :
    ∃ ε v, (A.sphereComplex ε).label {v} = some x := by
  have key : ∀ p, 0 < p → p ≤ n + 1 → ∀ η : ℤˣ,
      ∃ ε v, (A.sphereComplex ε).label {v} = some (A.stratum p η) := by
    intro p hp hn η
    obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (n + 2))))
      (show p ≤ (univ : Finset (Fin (n + 2))).card by simp; omega)
    obtain ⟨c, hc⟩ : ∃ c : ℤˣ, ∀ ε : ℤˣ,
        simplexBoundaryOrientation n ε (s.sort (· ≤ ·)) = ε * c := ⟨_, fun _ => rfl⟩
    refine ⟨η * c, barycentreNumber s, ?_⟩
    rw [A.label_sphereComplex (card_pos.1 (hs ▸ hp)) (hs ▸ hn), hc, mul_assoc,
      Int.units_mul_self, mul_one, hs]
  rcases hx with rfl | rfl | ⟨j, rfl⟩
  · simpa [stratum] using key (n + 1) (by omega) le_rfl 1
  · simpa [stratum] using key (n + 1) (by omega) le_rfl (-1)
  · obtain ⟨ε, v, h⟩ := key (n - j) (by omega) (by omega) 1
    refine ⟨ε, v, h.trans (congrArg some ?_)⟩
    simp only [stratum, dif_pos (show n - (j : ℕ) ≤ n by omega),
      dif_pos (show 0 < n - (j : ℕ) by omega)]
    rw [show (⟨n - (n - (j : ℕ)), _⟩ : Fin n) = j from
      Fin.ext (show n - (n - (j : ℕ)) = j by omega)]

/-- The labels of index `i` in the tuple. -/
abbrev UsedLabel (i : Fin (n + 1)) : Type u := {x : D.Label i // A.Uses ⟨i, x⟩}

instance (i : Fin (n + 1)) : Nonempty (A.UsedLabel i) :=
  Fin.cases ⟨⟨A.pos, Or.inl rfl⟩⟩ (fun j => ⟨⟨A.label j, Or.inr (Or.inr ⟨j, rfl⟩)⟩⟩) i

open Classical in
/-- A label as one of the tuple, itself if it is one. -/
def toUsed (i : Fin (n + 1)) (x : D.Label i) : A.UsedLabel i :=
  if h : A.Uses ⟨i, x⟩ then ⟨x, h⟩ else Classical.arbitrary _

/-- A label of the tuple is kept. -/
theorem val_toUsed {i : Fin (n + 1)} {x : D.Label i} (h : A.Uses ⟨i, x⟩) :
    (A.toUsed i x).1 = x := by
  rw [toUsed, dif_pos h]

/-- The adjacency map of the data, cut down to the labels of the tuple. -/
def usedAdjacency (i : Fin n) (y : A.UsedLabel i.castSucc) (ε : ℤˣ) :
    StratifiedComplex.Class A.UsedLabel (i + 1) :=
  Quot.map (StratifiedComplex.mapLabel A.toUsed) (fun _ _ h => h.mapLabel A.toUsed)
    (D.adjacency i y.1 ε)

end OrbifoldLabels

open StratifiedComplex

/-- The reverse with new labels is the reverse of the relabelled complex. -/
theorem StratifiedComplex.reverse_mapLabel {c : ℕ} {L L' : Fin (n + 1) → Type u}
    (f : ∀ i, L i → L' i) (S : StratifiedComplex L c) :
    S.reverse.mapLabel f = (S.mapLabel f).reverse := by
  refine StratifiedComplex.ext rfl (funext fun u => ?_)
  change (if _ then _ else _ : ℤˣ) = if _ then _ else _
  exact if_congr (isTop_mapLabel f).symm rfl rfl

namespace OrbifoldDatum

variable {k : Type w} [Field k] {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided]
  (A : OrbifoldDatum Z)

/-- Every sphere in a class of the data at a label of the datum carries labels of the datum. -/
theorem uses_of_class {i : Fin n} {y : D.Label i.castSucc}
    (hy : A.toOrbifoldLabels.Uses ⟨i.castSucc, y⟩) {ε : ℤˣ}
    {S : StratifiedComplex D.Label (i + 1)} (hS : Class.mk S = D.adjacency i y ε)
    {s : Finset ℕ} {x : Σ i, D.Label i} (hx : S.label s = some x) :
    A.toOrbifoldLabels.Uses x := by
  obtain ⟨η, v, hv⟩ := A.toOrbifoldLabels.exists_label_sphereComplex hy
  obtain ⟨z, o, hz, hc, ⟨hlast, -⟩ | ⟨i', y', δ, S', hzy, hS', -, -, -, ⟨e⟩⟩⟩ :=
    A.isModelledAt η v (show (_ : Option _).isSome by rw [hv]; rfl)
  · rw [hv, Option.some_inj] at hz
    subst hz
    exact absurd hlast (Fin.castSucc_lt_last i).ne
  rw [hv, Option.some_inj] at hz
  subst hz
  obtain rfl : i = i' := Fin.castSucc_injective _ (Sigma.mk.inj_iff.1 hzy).1
  obtain rfl : y = y' := eq_of_heq (Sigma.mk.inj_iff.1 hzy).2
  obtain ⟨r, hr⟩ : ∃ r, S'.label r = some x := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl
    · obtain ⟨f⟩ := class_mk_eq_mk_iff.1 (hS.trans hS'.symm)
      exact f.exists_label_eq hx
    · have h : Class.mk S' = Class.mk S.reverse :=
        hS'.trans ((D.adjacency_neg i y).trans (congrArg Class.reverse hS.symm))
      obtain ⟨f⟩ := class_mk_eq_mk_iff.1 h.symm
      exact f.exists_label_eq (P := S.reverse) hx
    · have h : Class.mk S = Class.mk S'.reverse :=
        hS.trans ((D.adjacency_neg i y).trans (congrArg Class.reverse hS'.symm))
      obtain ⟨f⟩ := class_mk_eq_mk_iff.1 h
      exact f.exists_label_eq (Q := S'.reverse) hx
    · obtain ⟨f⟩ := class_mk_eq_mk_iff.1 (hS.trans hS'.symm)
      exact f.exists_label_eq hx
  have hne : r.Nonempty := nonempty_of_mem_faces (P := S') (by rw [mem_faces, hr]; rfl)
  have hE : evenPart (r.image (2 * · + 1)) = ∅ := by
    simp [evenPart, filter_image]
  have hO : oddPart (r.image (2 * · + 1)) = r := by
    ext q
    simp only [oddPart, mem_image, mem_filter]
    constructor
    · rintro ⟨_, ⟨⟨a, ha, rfl⟩, -⟩, rfl⟩
      rwa [show (2 * a + 1) / 2 = a by omega]
    · exact fun hq => ⟨2 * q + 1, ⟨⟨q, hq, rfl⟩, by omega⟩, by omega⟩
  have hj : (joinSphere (0 + 1) ⟨i.castSucc, y⟩ o S').label (r.image (2 * · + 1)) = some x := by
    change joinLabel (n := n) (L := D.Label) (0 + 1) ⟨i.castSucc, y⟩ S' _ = _
    rw [joinLabel, hE, hO, if_neg (not_or.2 ⟨(hne.image _).ne_empty, not_or.2 ⟨not_not.2
      (empty_ssubset.2 (nonempty_range_iff.2 (by omega))), by simp⟩⟩), if_neg hne.ne_empty, hr]
  obtain ⟨t, ht⟩ := e.symm.exists_label_eq hj
  simp only [link, OrbifoldLabels.sphereComplex, OrbifoldLabels.dualComplex,
    OrbifoldLabels.dualLabel] at ht
  split_ifs at ht
  exact Option.some_inj.1 ht ▸ A.toOrbifoldLabels.uses_stratum _ _

/-- The labels of an orbifold datum with the spheres around them are defect data. -/
def restrictedData : DefectData.{u} n where
  Label := A.toOrbifoldLabels.UsedLabel
  adjacency := A.toOrbifoldLabels.usedAdjacency
  adjacency_neg i y := by
    rw [OrbifoldLabels.usedAdjacency, OrbifoldLabels.usedAdjacency, D.adjacency_neg]
    generalize D.adjacency i y.1 1 = C
    induction C using Quot.ind with
    | _ S => exact congrArg (Quot.mk _) (reverse_mapLabel _ S)
  exists_isDefectSphere i y ε := by
    obtain ⟨S, hS, hmod, o, hsph⟩ := D.exists_isDefectSphere i y.1 ε
    refine ⟨S.mapLabel A.toOrbifoldLabels.toUsed, ?_, fun v hv => ?_, o, ?_⟩
    · rw [OrbifoldLabels.usedAdjacency, ← hS]
      rfl
    · have hv' : v ∈ S.vertices := by simpa [vertices, faces_mapLabel] using hv
      obtain ⟨x, o', hx, hc, h⟩ := hmod v hv'
      have hlink : ∀ {R}, Equivalent (S.link v) R →
          Equivalent ((S.mapLabel A.toOrbifoldLabels.toUsed).link v)
            (R.mapLabel A.toOrbifoldLabels.toUsed) := fun h => by
        rw [link_mapLabel]; exact h.mapLabel _
      refine ⟨⟨x.1, A.toOrbifoldLabels.toUsed x.1 x.2⟩, o',
        by simp [StratifiedComplex.mapLabel, hx], hc, ?_⟩
      rcases h with ⟨hn, ho, he⟩ | ⟨j, z, δ, T, hxz, hT, ho, hδ, h0, he⟩
      · refine Or.inl ⟨hn, ho, ?_⟩
        rw [← empty_mapLabel A.toOrbifoldLabels.toUsed (x.1 + 1), ← joinSphere_mapLabel]
        exact hlink he
      · subst hxz
        refine Or.inr ⟨j, A.toOrbifoldLabels.toUsed _ z, δ, T.mapLabel A.toOrbifoldLabels.toUsed,
          rfl, ?_, ho, hδ, h0, ?_⟩
        · rw [OrbifoldLabels.usedAdjacency,
            A.toOrbifoldLabels.val_toUsed (A.uses_of_class y.2 hS hx), ← hT]
          rfl
        · rw [← joinSphere_mapLabel _ _ ⟨j.castSucc, z⟩]
          exact hlink he
    · rw [underlying_mapLabel]
      exact hsph

end OrbifoldDatum

end DefectTQFT

end
