/-
Defect data of dimension one and two from maps on labels.
-/
import Canon.Lemmas.DefectTQFT.Bord.Examples.Circle
import Canon.Lemmas.DefectTQFT.Bord.Examples.Line
import Canon.Lemmas.DefectTQFT.Bord.MapLabel
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints

/-!
# Defect data of dimension one and two

The sphere around a stratum of codimension one is a pair of points of opposite signs, so in
dimension one defect data are two sets of labels and a map that gives the two sides.

* `DefectTQFT.Witness.sidePair a b`: the side `a`, negative, and the side `b`, positive.
* `DefectTQFT.Witness.exists_sidePair`: the sphere around a stratum of codimension one in any data.
* `DefectTQFT.Witness.lineData`: data of dimension one from a map on labels.
* `DefectTQFT.Witness.planeData`: data of dimension two whose points sit in circles without walls.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT.Witness

open StratifiedComplex

variable {m : ℕ} {L : Fin (m + 2) → Type u}

/-- The two sides of a stratum of codimension one: `a` negative and `b` positive. -/
def sidePair (a b : L (Fin.last (m + 1))) : StratifiedComplex L (m + 1) :=
  dots L {0, 1} (fun v => if v = 1 then b else a) fun v => if v = 1 then 1 else -1

/-- The pair has the vertices `0` and `1`. -/
theorem mem_vertices_sidePair {a b : L (Fin.last (m + 1))} {v : ℕ} :
    v ∈ (sidePair a b).vertices ↔ v = 0 ∨ v = 1 := by
  simp [sidePair, mem_vertices_dots]

/-- The labels of the pair. -/
theorem label_sidePair (a b : L (Fin.last (m + 1))) :
    (sidePair a b).label {0} = some ⟨_, a⟩ ∧ (sidePair a b).label {1} = some ⟨_, b⟩ :=
  ⟨(label_dots (by simp)).trans (by simp), (label_dots (by simp)).trans (by simp)⟩

/-- The signs of the pair. -/
theorem orient_sidePair (a b : L (Fin.last (m + 1))) :
    (sidePair a b).orient {0} = -1 ∧ (sidePair a b).orient {1} = 1 :=
  ⟨(orient_dots (by simp)).trans (by simp), (orient_dots (by simp)).trans (by simp)⟩

/-- A complex of two points of opposite signs is the pair of its labels. -/
theorem equivalent_sidePair {P : StratifiedComplex L (m + 1)} {p q : ℕ}
    {a b : L (Fin.last (m + 1))} (hv : ∀ v ∈ P.vertices, v = p ∨ v = q)
    (hp : P.label {p} = some ⟨_, a⟩) (hq : P.label {q} = some ⟨_, b⟩)
    (hop : P.orient {p} = -1) (hoq : P.orient {q} = 1) : Equivalent P (sidePair a b) := by
  have hpq : p ≠ q := fun h => by rw [h, hoq] at hop; simp at hop
  obtain ⟨l0, l1⟩ := label_sidePair a b
  obtain ⟨o0, o1⟩ := orient_sidePair a b
  refine equivalent_of_renaming (fun v => if v = p then 0 else 1) (fun x hx y hy h => ?_)
    (fun v hv' => ?_) (fun v hv' => ?_) fun w hw => ?_
  · rcases hv x hx with rfl | rfl <;> rcases hv y hy with rfl | rfl <;>
      simp [hpq.symm] at h <;> simp
  · rcases hv v hv' with rfl | rfl
    · simp [l0, hp]
    · simp [hpq.symm, l1, hq]
  · rcases hv v hv' with rfl | rfl
    · simp [o0, hop]
    · simp [hpq.symm, o1, hoq]
  · rcases mem_vertices_sidePair.1 hw with rfl | rfl
    · exact ⟨p, show (P.label {p}).isSome by rw [hp]; rfl, if_pos rfl⟩
    · exact ⟨q, show (P.label {q}).isSome by rw [hq]; rfl, if_neg hpq.symm⟩

/-- Reversal exchanges the two sides. -/
theorem equivalent_reverse_sidePair (a b : L (Fin.last (m + 1))) :
    Equivalent (sidePair a b).reverse (sidePair b a) := by
  obtain ⟨l0, l1⟩ := label_sidePair a b
  obtain ⟨o0, o1⟩ := orient_sidePair a b
  refine equivalent_sidePair (p := 1) (q := 0)
    (fun v hv => (mem_vertices_sidePair.1 (show v ∈ (sidePair a b).vertices from hv)).symm)
    l1 l0 ?_ ?_
  · rw [orient_reverse (index_eq_last l1).2, o1]
  · rw [orient_reverse (index_eq_last l0).2, o0, neg_neg]

/-- The sides are determined by the class of the pair. -/
theorem sidePair_inj {a b a' b' : L (Fin.last (m + 1))} :
    Class.mk (sidePair a b) = Class.mk (sidePair a' b') ↔ a = a' ∧ b = b' := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  have key : ∀ {v : ℕ} {x : L (Fin.last (m + 1))}, (sidePair a b).label {v} = some ⟨_, x⟩ →
      x = if (sidePair a b).orient {v} = 1 then b' else a' := by
    intro v x hv
    obtain ⟨w, hw, ho⟩ := exists_of_equivalent (class_mk_eq_mk_iff.1 h) hv
    obtain rfl | rfl := mem_vertices_sidePair.1
      (show w ∈ (sidePair a' b').vertices from show (_ : Option _).isSome by rw [hw]; rfl)
    · rw [(label_sidePair a' b').1, Option.some_inj] at hw
      rw [← ho, (orient_sidePair a' b').1, if_neg (by decide)]
      exact (eq_of_heq (Sigma.mk.inj_iff.1 hw).2).symm
    · rw [(label_sidePair a' b').2, Option.some_inj] at hw
      rw [← ho, (orient_sidePair a' b').2, if_pos rfl]
      exact (eq_of_heq (Sigma.mk.inj_iff.1 hw).2).symm
  exact ⟨by simpa [(orient_sidePair a b).1] using key (label_sidePair a b).1,
    by simpa [(orient_sidePair a b).2] using key (label_sidePair a b).2⟩

/-- The two points of a plain sphere of dimension zero. -/
theorem vertices_plain (o : ℤˣ) :
    ∀ v ∈ (joinSphere (m + 1) ⟨Fin.last (m + 1), ⟨⟨⟩, rfl⟩⟩ o
      (StratifiedComplex.empty (bulkLabels.{u} (m + 1)) _)).vertices, v = 0 ∨ v = 2 :=
  fun v hv => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv
    exact eq_zero_or_two_of_label_joinSphere hx

/-- The pair is a decorated sphere on any adjacency maps. -/
theorem isDefectSphere_sidePair
    (adj : ∀ i : Fin (m + 1), L i.castSucc → ℤˣ → Class L (i + 1))
    (a b : L (Fin.last (m + 1))) : IsDefectSphere adj (i := Fin.last m) (sidePair a b) := by
  refine ⟨fun v hv => isModelledAt_of_shift_eq (n := m + 1) adj hv, 1, ?_⟩
  obtain ⟨l0, l1⟩ := label_sidePair a b
  obtain ⟨o0, o1⟩ := orient_sidePair a b
  obtain ⟨j0, j2, e0, e2⟩ := joinSphere_pair (L := bulkLabels.{u} (m + 1)) ⟨⟨⟩, rfl⟩ 1
    (StratifiedComplex.empty _ _)
  have hu : ∀ {v : ℕ} {x : L (Fin.last (m + 1))}, (sidePair a b).label {v} = some ⟨_, x⟩ →
      (sidePair a b).underlying.label {v} = some ⟨Fin.last (m + 1), ⟨⟨⟩, rfl⟩⟩ ∧
        (sidePair a b).underlying.orient {v} = (sidePair a b).orient {v} := fun {v x} h => by
    have h' : (sidePair a b).underlying.label {v} = some ⟨Fin.last (m + 1), ⟨⟨⟩, rfl⟩⟩ := by
      simp [underlying, h]
    exact ⟨h', if_pos (index_eq_last h').2⟩
  have hv : ∀ v ∈ (sidePair a b).underlying.vertices, v = 0 ∨ v = 1 := fun v h =>
    mem_vertices_sidePair.1 (show ((sidePair a b).label {v}).isSome by
      simpa [StratifiedComplex.vertices, mem_faces, underlying] using h)
  refine equivalent_of_renaming (n := m + 1) (2 * ·) (fun x _ y _ h => by simp only at h; omega)
    (fun v h => ?_) (fun v h => ?_) fun w hw => ?_
  · rcases hv v h with rfl | rfl
    · exact j0.trans (hu l0).1.symm
    · exact j2.trans (hu l1).1.symm
  · rcases hv v h with rfl | rfl
    · exact e0.trans ((hu l0).2.trans o0).symm
    · exact e2.trans ((hu l1).2.trans o1).symm
  · rcases vertices_plain 1 w hw with rfl | rfl
    · exact ⟨0, show (_ : Option _).isSome by rw [(hu l0).1]; rfl, rfl⟩
    · exact ⟨1, show (_ : Option _).isSome by rw [(hu l1).1]; rfl, rfl⟩

/-- A complex of points equivalent to two points has no third. -/
theorem eq_or_eq_of_equivalent {L' : Fin (m + 2) → Type u} {P Q : StratifiedComplex L' (m + 1)}
    (h : Equivalent P Q) {p q : ℕ} (hQ : ∀ v ∈ Q.vertices, v = p ∨ v = q) {a b c : ℕ}
    (ha : a ∈ P.vertices) (hb : b ∈ P.vertices) (hc : c ∈ P.vertices) :
    a = b ∨ a = c ∨ b = c := by
  obtain ⟨e⟩ := h
  choose x hx using fun (v : P.vertices) => exists_support_eq (P := P) (s := {(v : ℕ)}) v.2
  choose w hw using fun v : P.vertices => exists_eq_singleton (e.toHomeomorph (x v)).2.2.2.1
  have hin : ∀ v v' : P.vertices, w v = w v' → v.1 = v'.1 := by
    intro v v' hvv
    have he : ∀ z z' : Q.Space, Q.support z.1 = {w v} → Q.support z'.1 = {w v} → z = z' :=
      fun z z' hz hz' => Subtype.ext ((eq_single_of_support_subset_singleton z hz.subset).trans
        (eq_single_of_support_subset_singleton z' hz'.subset).symm)
    have := e.toHomeomorph.injective (he _ _ (hw v) (hvv ▸ hw v'))
    exact singleton_injective ((hx v).symm.trans (by rw [this, hx v']))
  have hwQ : ∀ v, w v = p ∨ w v = q := fun v =>
    hQ _ (show ({w v} : Finset ℕ) ∈ Q.faces from hw v ▸ (e.toHomeomorph (x v)).2.2.2.1)
  rcases hwQ ⟨a, ha⟩ with h1 | h1 <;> rcases hwQ ⟨b, hb⟩ with h2 | h2 <;>
    rcases hwQ ⟨c, hc⟩ with h3 | h3 <;>
    first
      | exact Or.inl (hin ⟨a, ha⟩ ⟨b, hb⟩ (h1.trans h2.symm))
      | exact Or.inr (Or.inl (hin ⟨a, ha⟩ ⟨c, hc⟩ (h1.trans h3.symm)))
      | exact Or.inr (Or.inr (hin ⟨b, hb⟩ ⟨c, hc⟩ (h2.trans h3.symm)))

/-- In any data the sphere around a stratum of codimension one is a pair of sides, which the
negative sign exchanges. -/
theorem exists_sidePair (D : DefectData.{u} (m + 1)) (x : D.Label (Fin.last m).castSucc) :
    ∃ a b, D.adjacency (Fin.last m) x 1 = Class.mk (sidePair a b) ∧
      D.adjacency (Fin.last m) x (-1) = Class.mk (sidePair b a) := by
  obtain ⟨S, hS, -, o, he⟩ := D.exists_isDefectSphere (Fin.last m) x 1
  obtain ⟨j0, j2, e0, e2⟩ := joinSphere_pair (L := bulkLabels.{u} (m + 1)) ⟨⟨⟩, rfl⟩ o
    (StratifiedComplex.empty _ _)
  obtain ⟨p, hp, hpo⟩ := exists_of_equivalent (equivalence_equivalent.symm he) j0
  obtain ⟨q, hq, hqo⟩ := exists_of_equivalent (equivalence_equivalent.symm he) j2
  replace hpo : S.underlying.orient {p} = -o := hpo.trans e0
  replace hqo : S.underlying.orient {q} = o := hqo.trans e2
  have hpq : p ≠ q := fun h => by
    subst h
    rcases Int.units_eq_one_or o with rfl | rfl <;> simp [hpo] at hqo
  have hv : ∀ v ∈ S.vertices, v = p ∨ v = q := fun v hv => by
    have hU : ∀ v, ((S.label {v}).isSome ↔ v ∈ S.underlying.vertices) := fun v => by
      simp [StratifiedComplex.vertices, mem_faces, underlying]
    rcases eq_or_eq_of_equivalent he (vertices_plain o) ((hU v).1 hv)
      (show p ∈ S.underlying.vertices from show (_ : Option _).isSome by rw [hp]; rfl)
      (show q ∈ S.underlying.vertices from show (_ : Option _).isSome by rw [hq]; rfl)
      with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h hpq]
  have hside : ∀ {v : ℕ} {s : ℤˣ} {z},
      S.underlying.label {v} = some z → S.underlying.orient {v} = s →
      ∃ y : D.Label (Fin.last (m + 1)), S.label {v} = some ⟨_, y⟩ ∧ S.orient {v} = s := by
    intro v s z hz hs
    obtain ⟨⟨i, y⟩, hy, -⟩ := Option.map_eq_some_iff.1 hz
    obtain rfl : i = Fin.last (m + 1) := (index_eq_last hy).1
    exact ⟨y, hy, (if_pos (index_eq_last hz).2).symm.trans hs⟩
  obtain ⟨y, hy, hyo⟩ := hside hp hpo
  obtain ⟨z, hz, hzo⟩ := hside hq hqo
  rw [D.adjacency_neg, ← hS]
  rcases Int.units_eq_one_or o with rfl | rfl
  · have h := equivalent_sidePair hv hy hz hyo hzo
    exact ⟨y, z, Quot.sound h, Quot.sound (equivalence_equivalent.trans
      (h.map Iso.reverse) (equivalent_reverse_sidePair y z))⟩
  · have h := equivalent_sidePair (fun v h => (hv v h).symm) hz hy hzo (by simpa using hyo)
    exact ⟨z, y, Quot.sound h, Quot.sound (equivalence_equivalent.trans
      (h.map Iso.reverse) (equivalent_reverse_sidePair z y))⟩

/-- The defect data of dimension one given by two sets of labels and the sides of each point. -/
def lineData (L : Fin 2 → Type u) (f : L 0 → L 1 × L 1) : DefectData.{u} 1 where
  Label := L
  adjacency
    | ⟨0, _⟩ => fun x ε => if ε = 1 then Class.mk (sidePair (m := 0) (f x).1 (f x).2)
        else Class.mk (sidePair (m := 0) (f x).2 (f x).1)
  adjacency_neg i x := by
    match i with
    | ⟨0, _⟩ =>
      dsimp only
      rw [if_neg (by decide), if_pos rfl]
      exact (Quot.sound (equivalent_reverse_sidePair (m := 0) (f x).1 (f x).2)).symm
  exists_isDefectSphere i x ε := by
    match i with
    | ⟨0, _⟩ =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, (if_pos rfl).symm, isDefectSphere_sidePair (m := 0) _ _ _⟩
      · exact ⟨_, (if_neg (by decide)).symm, isDefectSphere_sidePair (m := 0) _ _ _⟩

/-- A circle in the region `r`, without walls. -/
def regionCircle {L : Fin 3 → Type} (r : L 2) : StratifiedComplex L 1 :=
  circleComplex.mapLabel fun i (h : bulkLabels.{0} 2 i) =>
    cast (congrArg L (show Fin.last 2 = i from h.2.symm)) r

/-- The plain circle of three edges is a sphere. -/
theorem equivalent_underlying_circle : Equivalent circleComplex.underlying
    (joinSphere 1 ⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ 1 (StratifiedComplex.empty (bulkLabels.{0} 2) 3)) := by
  have hf : Set.InjOn (2 * ·) circleComplex.underlying.vertices :=
    fun x _ y _ h => by simp only at h; omega
  obtain ⟨e, -⟩ := exists_iso_map circleComplex.underlying hf
  have h : joinSphere 1 ⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ 1 (StratifiedComplex.empty (bulkLabels.{0} 2) 3) =
      circleComplex.underlying.map (2 * ·) := by
    refine eq_map hf (fun u hu => ?_) (fun t ht => ?_) fun u hu => ?_
    · have hu' : u ∈ circleFaces :=
        mem_circleFaces_of_mem (by simpa [mem_faces, underlying] using hu)
      have : circleComplex.underlying.label u = some ⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ := by
        simp [underlying, circleComplex, hu']
      rw [this]
      simp only [circleFaces, mem_insert, mem_singleton] at hu'
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have key : ∀ t ∈ ({0, 2, 4} : Finset ℕ).powerset, t ≠ ∅ → t ≠ {0, 2, 4} →
          ∃ s ∈ circleFaces, s.image (2 * ·) = t := by decide
      have ht' := ht
      change (joinLabel (L := bulkLabels.{0} 2) 1 ⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩
        (StratifiedComplex.empty (bulkLabels.{0} 2) 3) t).isSome at ht'
      simp only [joinLabel] at ht'
      split_ifs at ht' with h1 h2
      · simp at ht'
      · simp only [not_or, not_not] at h1
        have hsub : t ⊆ ({0, 2, 4} : Finset ℕ) := fun w hw => by
          have h := subset_of_parts subset_rfl subset_rfl hw
          rw [h2, image_empty, Finset.union_empty, mem_image] at h
          obtain ⟨k, hk, rfl⟩ := h
          have := mem_range.1 (h1.2.1.subset hk)
          simp only [Fin.val_last] at this
          interval_cases k <;> simp
        obtain ⟨s, hs, rfl⟩ := key t (mem_powerset.2 hsub) h1.1 fun h => by
          subst h
          exact h1.2.1.not_subset (by decide)
        exact ⟨s, by simp [mem_faces, underlying, circleComplex, hs], rfl⟩
      · simp [StratifiedComplex.empty] at ht'
    · have hu' : u ∈ circleFaces :=
        mem_circleFaces_of_mem (by simpa [mem_faces, underlying] using hu.mem_faces)
      obtain ⟨x, hx, hc⟩ := hu
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      simp only [Fin.val_last] at hc
      simp only [circleFaces, mem_insert, mem_singleton] at hu'
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | (simp at hc; done)
        | rfl
  exact h ▸ ⟨e⟩

/-- A circle without walls is a decorated sphere on any adjacency maps. -/
theorem isDefectSphere_regionCircle {L : Fin 3 → Type}
    (adj : ∀ i : Fin 2, L i.castSucc → ℤˣ → Class L (i + 1)) (r : L 2) :
    IsDefectSphere adj (i := 0) (regionCircle r) := by
  refine IsDefectSphere.mapLabel (adj := (DefectData.closed.{0} 2).adjacency) _
    (fun i (y : bulkLabels.{0} 2 i.castSucc) => isEmptyElim y)
    ⟨fun v hv => isModelledAt_circle hv, 1, equivalent_underlying_circle⟩

/-- Defect data of dimension two: the sides of each line, and the region of the circle without
walls around each point. -/
def planeData (L : Fin 3 → Type) (f₁ : L 1 → L 2 × L 2) (f₀ : L 0 → L 2) : DefectData.{0} 2 where
  Label := L
  adjacency
    | ⟨0, _⟩ => fun x ε => if ε = 1 then Class.mk (regionCircle (f₀ x))
        else Class.mk (regionCircle (f₀ x)).reverse
    | ⟨1, _⟩ => fun x ε => if ε = 1 then Class.mk (sidePair (m := 1) (f₁ x).1 (f₁ x).2)
        else Class.mk (sidePair (m := 1) (f₁ x).2 (f₁ x).1)
  adjacency_neg i x := by
    match i with
    | ⟨0, _⟩ =>
      dsimp only
      rw [if_neg (by decide), if_pos rfl]
      rfl
    | ⟨1, _⟩ =>
      dsimp only
      rw [if_neg (by decide), if_pos rfl]
      exact (Quot.sound (equivalent_reverse_sidePair (m := 1) (f₁ x).1 (f₁ x).2)).symm
  exists_isDefectSphere i x ε := by
    match i with
    | ⟨0, _⟩ =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, (if_pos rfl).symm, isDefectSphere_regionCircle _ _⟩
      · exact ⟨_, (if_neg (by decide)).symm, (isDefectSphere_regionCircle _ _).reverse⟩
    | ⟨1, _⟩ =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, (if_pos rfl).symm, isDefectSphere_sidePair (m := 1) _ _ _⟩
      · exact ⟨_, (if_neg (by decide)).symm, isDefectSphere_sidePair (m := 1) _ _ _⟩

end DefectTQFT.Witness

end
