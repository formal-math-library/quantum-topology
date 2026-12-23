/-
The triangulated cylinder over a surface triangulated by a decorated complex.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.DefectTQFT.Bord.TensorLaws
import Canon.Lemmas.DefectTQFT.RTDefect.PrismOrdering
import Canon.Lemmas.DefectTQFT.RTDefect.SortedSurface

/-!
# The cylinder over a triangulated decorated surface

If a decorated complex triangulates an oriented surface, the two layers of prisms over the
triangulation, numbered in the order of the names, triangulate the cylinder over the surface by
the cylinder of the complex, and on the two ends restrict to the triangulation of the surface.

## Main results

* `DefectTQFT.RTDefect.exists_cylinderTriangulation`: this triangulation.
-/

open scoped Manifold ContDiff
open Finset AbstractSimplicialComplex TriangulationB

noncomputable section

universe u

namespace DefectTQFT.RTDefect

/-- The name in the cylinder of a vertex of the prism of the layer `k`: `3 v + k` below and
`3 v + k + 1` above. -/
def layerName {n : ℕ} (v : Fin n → ℕ) (k : Fin 2) : Fin (n + n) → ℕ :=
  Fin.addCases (fun a => 3 * v a + k) fun a => 3 * v a + k + 1

/-- The name of a bottom vertex. -/
theorem layerName_castAdd {n : ℕ} (v : Fin n → ℕ) (k : Fin 2) (a : Fin n) :
    layerName v k (Fin.castAdd n a) = 3 * v a + k :=
  Fin.addCases_left a

/-- The name of a top vertex. -/
theorem layerName_natAdd {n : ℕ} (v : Fin n → ℕ) (k : Fin 2) (a : Fin n) :
    layerName v k (Fin.natAdd n a) = 3 * v a + k + 1 :=
  Fin.addCases_right a

/-- What a name tells about its vertex. -/
theorem layerName_spec {n : ℕ} (v : Fin n → ℕ) (k : Fin 2) (j : Fin (n + n)) :
    layerName v k j / 3 = v (prismProj n j) ∧
      layerName v k j % 3 = (k : ℕ) + if n ≤ (j : ℕ) then 1 else 0 := by
  have hk := k.isLt
  induction j using Fin.addCases with
  | left a =>
    rw [layerName_castAdd, prismProj_castAdd,
      if_neg (show ¬ n ≤ ((Fin.castAdd n a : Fin (n + n)) : ℕ) from not_le.2 a.isLt)]
    omega
  | right a =>
    rw [layerName_natAdd, prismProj_natAdd,
      if_pos (show n ≤ ((Fin.natAdd n a : Fin (n + n)) : ℕ) from Nat.le_add_right n a)]
    omega

/-- The names of a layer are distinct. -/
theorem injective_layerName {n : ℕ} {v : Fin n → ℕ} (hv : Function.Injective v) (k : Fin 2) :
    Function.Injective (layerName v k) := by
  intro i j h
  obtain ⟨h1, h2⟩ := layerName_spec v k i
  obtain ⟨h3, h4⟩ := layerName_spec v k j
  rw [h] at h1 h2
  have hp : prismProj n i = prismProj n j := hv (h1.symm.trans h3)
  induction i using Fin.addCases with
  | left a =>
    induction j using Fin.addCases with
    | left b => rw [prismProj_castAdd, prismProj_castAdd] at hp; rw [hp]
    | right b =>
      rw [if_neg (show ¬ n ≤ ((Fin.castAdd n a : Fin (n + n)) : ℕ) from not_le.2 a.isLt)] at h2
      rw [if_pos (show n ≤ ((Fin.natAdd n b : Fin (n + n)) : ℕ) from Nat.le_add_right n b)] at h4
      omega
  | right a =>
    induction j using Fin.addCases with
    | left b =>
      rw [if_pos (show n ≤ ((Fin.natAdd n a : Fin (n + n)) : ℕ) from Nat.le_add_right n a)] at h2
      rw [if_neg (show ¬ n ≤ ((Fin.castAdd n b : Fin (n + n)) : ℕ) from not_le.2 b.isLt)] at h4
      omega
    | right b => rw [prismProj_natAdd, prismProj_natAdd] at hp; rw [hp]

/-- A listing of four vertices of a prism over triangles, its names increasing, is a staircase. -/
theorem exists_eq_staircase {n : ℕ} {v : Fin n → ℕ} (hv : StrictMono v) (k : Fin 2)
    {a : Fin 4 → Fin (n + n)} (ha : StrictMono (layerName v k ∘ a))
    (hord : ∀ x y : Fin n, Fin.natAdd n x ∈ Finset.univ.image a →
      Fin.castAdd n y ∈ Finset.univ.image a → y ≤ x)
    (hcard : (Finset.univ.image (prismProj n ∘ a)).card ≤ 3) :
    ∃ (p : Fin 3) (b : Fin 3 → Fin n), StrictMono b ∧ a = staircase p b := by
  set c := prismProj n ∘ a with hc
  set up : Fin 4 → Prop := fun i => n ≤ (a i : ℕ) with hup
  have hlt : ∀ {i j : Fin 4}, i < j →
      c i < c j ∨ c i = c j ∧ ¬ up i ∧ up j := fun {i j} hij => by
    have h : layerName v k (a i) < layerName v k (a j) := ha hij
    obtain ⟨h1, h2⟩ := layerName_spec v k (a i)
    obtain ⟨h3, h4⟩ := layerName_spec v k (a j)
    rcases lt_trichotomy (c i) (c j) with hcc | hcc | hcc
    · exact Or.inl hcc
    · refine Or.inr ⟨hcc, ?_⟩
      have : v (prismProj n (a i)) = v (prismProj n (a j)) := congrArg v hcc
      by_cases hi : n ≤ (a i : ℕ) <;> by_cases hj : n ≤ (a j : ℕ) <;>
        first
          | exact ⟨hi, hj⟩
          | (exfalso; simp only [hi, hj, if_true, if_false] at h2 h4; omega)
    · have : v (prismProj n (a j)) < v (prismProj n (a i)) := hv hcc
      have hk := k.isLt
      split_ifs at h2 h4 <;> omega
  have hsplit : ∀ i, (up i → a i = Fin.natAdd n (c i)) ∧ (¬ up i → a i = Fin.castAdd n (c i)) := by
    intro i
    simp only [hup, hc, Function.comp_apply]
    generalize a i = j
    induction j using Fin.addCases with
    | left x =>
      exact ⟨fun h => absurd h (show ¬ n ≤ ((Fin.castAdd n x : Fin (n + n)) : ℕ) from
        not_le.2 x.isLt), fun _ => by rw [prismProj_castAdd]⟩
    | right x =>
      exact ⟨fun _ => by rw [prismProj_natAdd],
        fun h => absurd (show n ≤ ((Fin.natAdd n x : Fin (n + n)) : ℕ) from Nat.le_add_right n x) h⟩
  have hmono : ∀ {i j : Fin 4}, i < j → up i → up j := fun {i j} hij hi => by
    by_contra hj
    have hle : c j ≤ c i := hord (c i) (c j)
      ((hsplit i).1 hi ▸ Finset.mem_image_of_mem a (Finset.mem_univ i))
      ((hsplit j).2 hj ▸ Finset.mem_image_of_mem a (Finset.mem_univ j))
    rcases hlt hij with h | h
    · exact absurd h hle.not_gt
    · exact h.2.1 hi
  obtain ⟨p, hp⟩ : ∃ p : Fin 3, c p.castSucc = c p.succ := by
    by_contra h
    push Not at h
    have hcs : StrictMono c := Fin.strictMono_iff_lt_succ.2 fun p =>
      (hlt (Fin.castSucc_lt_succ (i := p))).resolve_right fun h' => h p h'.1
    rw [Finset.card_image_of_injective _ hcs.injective] at hcard
    simp at hcard
  obtain ⟨hlo, hhi⟩ : ¬ up p.castSucc ∧ up p.succ :=
    ((hlt (Fin.castSucc_lt_succ (i := p))).resolve_left (fun h => h.ne hp)).2
  have hlow : ∀ i : Fin 4, i ≤ p.castSucc → a i = Fin.castAdd n (c i) := fun i hi =>
    (hsplit i).2 fun h => hlo (hi.eq_or_lt.elim (fun e => e ▸ h) fun h' => hmono h' h)
  have hhigh : ∀ i : Fin 4, p.succ ≤ i → a i = Fin.natAdd n (c i) := fun i hi =>
    (hsplit i).1 (hi.eq_or_lt.elim (fun e => e ▸ hhi) fun h' => hmono h' hhi)
  have hstep : ∀ {i j : Fin 4}, i < j → (j ≤ p.castSucc ∨ p.succ ≤ i) → c i < c j := by
    intro i j hij h
    refine (hlt hij).resolve_right fun h' => ?_
    rcases h with h | h
    · exact hlo (h.eq_or_lt.elim (fun e => e ▸ h'.2.2) fun hh => hmono hh h'.2.2)
    · exact h'.2.1 (h.eq_or_lt.elim (fun e => e ▸ hhi) fun hh => hmono hh hhi)
  fin_cases p
  · refine ⟨0, ![c 0, c 2, c 3], Fin.strictMono_iff_lt_succ.2 fun i => ?_, funext fun i => ?_⟩
    · fin_cases i
      · exact lt_of_eq_of_lt hp (hstep (i := 1) (j := 2) (by decide) (Or.inr le_rfl))
      · exact hstep (i := 2) (j := 3) (by decide) (Or.inr (by decide))
    · fin_cases i
      · exact hlow 0 le_rfl
      · exact (hhigh 1 le_rfl).trans (congrArg (Fin.natAdd n) hp.symm)
      · exact hhigh 2 (by decide)
      · exact hhigh 3 (by decide)
  · refine ⟨1, ![c 0, c 1, c 3], Fin.strictMono_iff_lt_succ.2 fun i => ?_, funext fun i => ?_⟩
    · fin_cases i
      · exact hstep (i := 0) (j := 1) (by decide) (Or.inl le_rfl)
      · exact lt_of_eq_of_lt hp (hstep (i := 2) (j := 3) (by decide) (Or.inr le_rfl))
    · fin_cases i
      · exact hlow 0 (by decide)
      · exact hlow 1 le_rfl
      · exact (hhigh 2 le_rfl).trans (congrArg (Fin.natAdd n) hp.symm)
      · exact hhigh 3 (by decide)
  · refine ⟨2, ![c 0, c 1, c 2], Fin.strictMono_iff_lt_succ.2 fun i => ?_, funext fun i => ?_⟩
    · fin_cases i
      · exact hstep (i := 0) (j := 1) (by decide) (Or.inl (by decide))
      · exact hstep (i := 1) (j := 2) (by decide) (Or.inl le_rfl)
    · fin_cases i
      · exact hlow 0 (by decide)
      · exact hlow 1 (by decide)
      · exact hlow 2 le_rfl
      · exact (hhigh 3 le_rfl).trans (congrArg (Fin.natAdd n) hp.symm)

open Classical in
/-- The upper vertices of a staircase with the step at `p`, by their names. -/
theorem card_upper_staircase {n : ℕ} (v : Fin n → ℕ) (k : Fin 2) (p : Fin 3) (b : Fin 3 → Fin n)
    (h : Function.Injective (layerName v k ∘ staircase p b)) :
    ((Finset.univ.image (layerName v k ∘ staircase p b)).filter fun q =>
        ∃ q' ∈ Finset.univ.image (layerName v k ∘ staircase p b), q' % 3 < q % 3).card =
      (Finset.univ.filter fun i : Fin 4 => (p : ℕ) < i).card := by
  rw [← Finset.card_image_of_injective (Finset.univ.filter fun i : Fin 4 => (p : ℕ) < i) h]
  refine congrArg Finset.card (Finset.ext fun q => ?_)
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
    Function.comp_apply]
  constructor
  · rintro ⟨⟨i, rfl⟩, j, hj⟩
    refine ⟨i, ?_, rfl⟩
    simp only [(layerName_spec v k _).2, le_staircase_iff] at hj
    by_contra hi
    rw [if_neg hi] at hj
    omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, rfl⟩, 0, ?_⟩
    simp only [(layerName_spec v k _).2, le_staircase_iff]
    rw [if_pos hi, if_neg (by simp)]
    omega

/-- A staircase covers its triangle. -/
theorem image_stairProj : ∀ p : Fin 3, Finset.univ.image (stairProj p) = Finset.univ := by decide

/-- The number of vertices below the highest level of a staircase with the step at `p`. -/
theorem neg_one_pow_card_stair : ∀ p : Fin 3,
    ((-1 : ℤˣ)) ^ ((Finset.univ.filter fun i : Fin 4 => (p : ℕ) < i).card + 1) =
      (-1) ^ (p : ℕ) := by
  decide

open StratifiedComplex Prebordism in
/-- **The cylinder** over a surface triangulated by a decorated complex is triangulated by the
cylinder of the complex, compatibly with the inclusions of the two ends. -/
theorem exists_cylinderTriangulation {D : DefectData.{u} 3} (M : BordismB.ClosedOrientedManifold 2)
    (O : DefectObj D) (S₁ : TriangulationB M.carrier) (v₁ : Fin S₁.numVertices → ℕ)
    (hcl₁ : TriangulationB.IsOfClass (𝓡 2) 1 S₁) (hv₁ : Function.Injective v₁)
    (hfaces₁ : ∀ s, s ∈ S₁.faces ↔ s.image v₁ ∈ O.complex.faces)
    (hrange₁ : ∀ t ∈ O.complex.faces, (t : Set ℕ) ⊆ Set.range v₁)
    (hsign₁ : ∀ a : Fin (2 + 1) → Fin S₁.numVertices, StrictMono (v₁ ∘ a) →
      Finset.univ.image a ∈ S₁.faces →
        HasSimplexSign S₁ M.orientation a (O.complex.orient (Finset.univ.image (v₁ ∘ a)))) :
    ∃ (T : TriangulationB (BordismB.cylinder M).carrier) (w : Fin T.numVertices → ℕ),
      (TriangulationB.IsOfClass (𝓡∂ (2 + 1)) 1 T ∧ Function.Injective w ∧
        (∀ s, s ∈ T.faces ↔ s.image w ∈ (DefectBordism.cylinder O).complex.faces) ∧
        (∀ t ∈ (DefectBordism.cylinder O).complex.faces, (t : Set ℕ) ⊆ Set.range w) ∧
        ∀ a : Fin (3 + 1) → Fin T.numVertices, StrictMono (w ∘ a) →
          Finset.univ.image a ∈ T.faces →
            HasSimplexSign T (BordismB.cylinder M).orientation a
              ((DefectBordism.cylinder O).complex.orient (Finset.univ.image (w ∘ a)))) ∧
      (∀ (y : S₁.complex.stdRealization) (z : T.complex.stdRealization),
        (∀ i j, w j = (DefectBordism.cylinder O).inMap (v₁ i) →
          (z : Fin T.numVertices → ℝ) j = (y : Fin S₁.numVertices → ℝ) i) →
        T.toHomeomorph z = (BordismB.cylinder M).inEnd (S₁.toHomeomorph y)) ∧
      ∀ (y : S₁.complex.stdRealization) (z : T.complex.stdRealization),
        (∀ i j, w j = (DefectBordism.cylinder O).outMap (v₁ i) →
          (z : Fin T.numVertices → ℝ) j = (y : Fin S₁.numVertices → ℝ) i) →
        T.toHomeomorph z = (BordismB.cylinder M).outEnd (S₁.toHomeomorph y) := by
  classical
  obtain ⟨S₀, v, hv, ⟨hcl, -, hfaces, hrange, hsign⟩, hpoint⟩ :=
    exists_sorted_triangulation hcl₁ hv₁ hfaces₁ hrange₁ hsign₁
  obtain ⟨T, g₀, g₁, hT, hTcl⟩ : ∃ (T : TriangulationB (BordismB.cylinder M).carrier)
      (g₀ g₁ : Fin (S₀.numVertices + S₀.numVertices) → Fin T.numVertices),
      IsAmalgam (T₀ := prismCylinder (m := 2) S₀) (T₁ := prismCylinder (m := 2) S₀) T
          (halfMap (m := 2) 0) (halfMap (m := 2) 1)
          (Fin.natAdd S₀.numVertices) (Fin.castAdd S₀.numVertices) g₀ g₁ ∧
        T.IsOfClass (𝓡∂ (2 + 1)) 1 := exists_twoLayerPrism (m := 2) hcl
  set P := O.complex
  let g : Fin 2 → Fin (S₀.numVertices + S₀.numVertices) → Fin T.numVertices := ![g₀, g₁]
  have hg : ∀ k, Function.Injective (g k) := fun k => by
    fin_cases k
    exacts [hT.strictMono₀.injective, hT.strictMono₁.injective]
  have hmem : ∀ k, ∀ s ∈ (prismCylinder (m := 2) S₀).faces, s.image (g k) ∈ T.faces := fun k => by
    fin_cases k
    exacts [hT.mem₀, hT.mem₁]
  have happly : ∀ k, ∀ (y : (prismCylinder (m := 2) S₀).complex.stdRealization)
      (y' : T.complex.stdRealization), (∀ j, y'.1 (g k j) = y.1 j) →
        T.toHomeomorph y' = halfMap k ((prismCylinder (m := 2) S₀).toHomeomorph y) := fun k => by
    fin_cases k
    exacts [hT.apply₀, hT.apply₁]
  have hcov : ∀ x, ∃ k j, g k j = x := fun x => by
    rcases hT.cover x with ⟨j, hj⟩ | ⟨j, hj⟩
    exacts [⟨0, j, hj⟩, ⟨1, j, hj⟩]
  have hcomm : ∀ u, g₀ (Fin.natAdd S₀.numVertices u) = g₁ (Fin.castAdd S₀.numVertices u) := hT.comm
  have hagree : ∀ j j', g₀ j = g₁ j' → layerName v 0 j = layerName v 1 j' := fun j j' h => by
    obtain ⟨u, rfl, rfl⟩ := hT.inter j j' h
    rw [layerName_natAdd, layerName_castAdd]
    rfl
  choose kOf jOf hOf using hcov
  let w : Fin T.numVertices → ℕ := fun x => layerName v (kOf x) (jOf x)
  have hw : ∀ k j, w (g k j) = layerName v k j := fun k j => by
    have h := hOf (g k j)
    show layerName v (kOf (g k j)) (jOf (g k j)) = _
    generalize kOf (g k j) = k' at h ⊢
    generalize jOf (g k j) = j' at h ⊢
    fin_cases k <;> fin_cases k'
    · rw [(hg 0) h]
    · exact (hagree _ _ h.symm).symm
    · exact hagree _ _ h
    · rw [(hg 1) h]
  have hwinj : Function.Injective w := fun x y h => by
    obtain ⟨k, j, rfl⟩ : ∃ k j, g k j = x := ⟨_, _, hOf x⟩
    obtain ⟨k', j', rfl⟩ : ∃ k j, g k j = y := ⟨_, _, hOf y⟩
    rw [hw, hw] at h
    have e01 : ∀ j j', layerName v 0 j = layerName v 1 j' → g₀ j = g₁ j' := fun j j' h => by
      obtain ⟨h1, h2⟩ := layerName_spec v 0 j
      obtain ⟨h3, h4⟩ := layerName_spec v 1 j'
      rw [h] at h1 h2
      simp only [Fin.val_zero, Fin.val_one] at h2 h4
      have hp : prismProj _ j = prismProj _ j' := hv.injective (h1.symm.trans h3)
      induction j using Fin.addCases with
      | left a =>
        rw [if_neg (show ¬ S₀.numVertices ≤ ((Fin.castAdd S₀.numVertices a : Fin (_ + _)) : ℕ) from
          not_le.2 a.isLt)] at h2
        omega
      | right a =>
        induction j' using Fin.addCases with
        | left b => rw [prismProj_natAdd, prismProj_castAdd] at hp; rw [hp, hcomm]
        | right b =>
          rw [if_pos (show S₀.numVertices ≤ ((Fin.natAdd S₀.numVertices a : Fin (_ + _)) : ℕ) from
            Nat.le_add_right _ a)] at h2
          rw [if_pos (show S₀.numVertices ≤ ((Fin.natAdd S₀.numVertices b : Fin (_ + _)) : ℕ) from
            Nat.le_add_right _ b)] at h4
          omega
    fin_cases k <;> fin_cases k'
    · rw [injective_layerName hv.injective 0 h]
    · exact e01 _ _ h
    · exact (e01 _ _ h.symm).symm
    · rw [injective_layerName hv.injective 1 h]
  have hv3 : ∀ x, w x / 3 ∈ P.vertices := fun x => by
    obtain ⟨k, j, rfl⟩ : ∃ k j, g k j = x := ⟨_, _, hOf x⟩
    rw [hw, (layerName_spec v k j).1]
    have := (hfaces {prismProj _ j}).1 (S₀.singleton_mem _)
    rwa [Finset.image_singleton] at this
  have hsurj : ∀ (k : Fin 2) (q : ℕ), q / 3 ∈ P.vertices →
      (q % 3 = k ∨ q % 3 = (k : ℕ) + 1) → ∃ j, layerName v k j = q := fun k q hq hk => by
    obtain ⟨a, ha⟩ := hrange _ hq (Finset.mem_singleton_self _)
    rcases hk with hk | hk
    · exact ⟨Fin.castAdd _ a, by rw [layerName_castAdd, ha]; omega⟩
    · exact ⟨Fin.natAdd _ a, by rw [layerName_natAdd, ha]; omega⟩
  have hproj : ∀ (k : Fin 2) (t : Finset (Fin (S₀.numVertices + S₀.numVertices))),
      (t.image (layerName v k)).image (· / 3) = (t.image (prismProj _)).image v := fun k t => by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun j _ => (layerName_spec v k j).1
  have hprism : ∀ (k : Fin 2) (t : Finset (Fin (S₀.numVertices + S₀.numVertices))),
      t ∈ S₀.prismFaces ↔ t.image (layerName v k) ∈ (Prebordism.prism P).faces := fun k t => by
    rw [mem_faces, label_prism_def, Prebordism.prismLabel]
    constructor
    · intro ht
      have hcond : (∀ p ∈ t.image (layerName v k), ∀ q ∈ t.image (layerName v k),
          p % 3 ≤ q % 3 + 1) ∧ ∀ p ∈ t.image (layerName v k), ∀ q ∈ t.image (layerName v k),
            p % 3 < q % 3 → p / 3 ≤ q / 3 := by
        refine ⟨fun p hp q hq => ?_, fun p hp q hq hpq => ?_⟩
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
          rw [(layerName_spec v k i).2, (layerName_spec v k j).2]
          split_ifs <;> omega
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
          rw [(layerName_spec v k i).1, (layerName_spec v k j).1]
          rw [(layerName_spec v k i).2, (layerName_spec v k j).2] at hpq
          induction i using Fin.addCases with
          | left a =>
            induction j using Fin.addCases with
            | left b =>
              rw [if_neg (show ¬ _ ≤ ((Fin.castAdd S₀.numVertices a : Fin (_ + _)) : ℕ) from
                not_le.2 a.isLt),
                if_neg (show ¬ _ ≤ ((Fin.castAdd S₀.numVertices b : Fin (_ + _)) : ℕ)
                from not_le.2 b.isLt)] at hpq
              omega
            | right b =>
              rw [prismProj_castAdd, prismProj_natAdd]
              exact hv.monotone (ht.2 b a hj hi)
          | right a =>
            rw [if_pos (show _ ≤ ((Fin.natAdd S₀.numVertices a : Fin (_ + _)) : ℕ) from
              Nat.le_add_right _ a)] at hpq
            split_ifs at hpq <;> omega
      rw [if_pos hcond, hproj]
      exact (hfaces _).1 ht.1
    · intro h
      split_ifs at h with hc
      · rw [hproj] at h
        refine ⟨(hfaces _).2 h, fun a b ha hb => hv.le_iff_le.1 ?_⟩
        have := hc.2 _ (Finset.mem_image_of_mem _ hb) _ (Finset.mem_image_of_mem _ ha)
        simp only [layerName_natAdd, layerName_castAdd] at this
        have hk := k.isLt
        have := this (by omega)
        omega
      · simp at h
  refine ⟨T, w, ⟨hTcl, hwinj, fun s => ⟨fun hs => ?_, fun hs => ?_⟩, fun t ht q hq => ?_,
    fun a ha hs => ?_⟩, fun y z hz => ?_, fun y z hz => ?_⟩
  · show s.image w ∈ (Prebordism.prism P).faces
    obtain ⟨k, t, ht, rfl⟩ : ∃ k, ∃ t ∈ S₀.prismFaces, t.image (g k) = s := by
      rcases hT.exists_mem s hs with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
      exacts [⟨0, t, ht, h⟩, ⟨1, t, ht, h⟩]
    rw [Finset.image_image, show w ∘ g k = layerName v k from funext (hw k)]
    exact (hprism k t).1 ht
  · change s.image w ∈ (Prebordism.prism P).faces at hs
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, ∀ x ∈ s, w x % 3 = k ∨ w x % 3 = (k : ℕ) + 1 := by
      have hl : ∀ x ∈ s, ∀ y ∈ s, w x % 3 ≤ w y % 3 + 1 := fun x hx y hy => by
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hs
        exact (label_prism hl).1.1 _ (Finset.mem_image_of_mem w hx) _ (Finset.mem_image_of_mem w hy)
      by_cases h0 : ∃ x ∈ s, w x % 3 = 0
      · obtain ⟨x, hx, h0⟩ := h0
        refine ⟨0, fun y hy => ?_⟩
        have := hl y hy x hx
        simp only [Fin.val_zero]
        omega
      · push Not at h0
        refine ⟨1, fun y hy => ?_⟩
        have := h0 y hy
        simp only [Fin.val_one]
        omega
    have hsub : ∀ x ∈ s, x ∈ Finset.univ.image (g k) := fun x hx => by
      obtain ⟨j, hj⟩ := hsurj k (w x) (hv3 x) (hk x hx)
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hwinj ((hw k j).trans hj)⟩
    obtain ⟨t, -, rfl⟩ := Finset.subset_image_iff.1 (show s ⊆ Finset.univ.image (g k) from hsub)
    rw [Finset.image_image, show w ∘ g k = layerName v k from funext (hw k)] at hs
    exact hmem k t ((hprism k t).2 hs)
  · change t ∈ (Prebordism.prism P).faces at ht
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ht
    have hq3 : q / 3 ∈ P.vertices :=
      mem_vertices_of_mem (P := P) (s := t.image (· / 3))
        (show (P.label (t.image (· / 3))).isSome by rw [(label_prism hl).2]; rfl)
        (Finset.mem_image_of_mem (· / 3) (Finset.mem_coe.1 hq))
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, q % 3 = k ∨ q % 3 = (k : ℕ) + 1 :=
      (show q % 3 ≤ 1 ∨ q % 3 = 2 by omega).elim
        (fun h => ⟨0, by simp only [Fin.val_zero]; omega⟩)
        fun h => ⟨1, by simp only [Fin.val_one]; omega⟩
    obtain ⟨j, hj⟩ := hsurj k q hq3 hk
    exact ⟨g k j, (hw k j).trans hj⟩
  · show HasSimplexSign T _ a ((Prebordism.prism P).orient (Finset.univ.image (w ∘ a)))
    obtain ⟨k, t, ht, hts⟩ : ∃ k, ∃ t ∈ S₀.prismFaces, t.image (g k) = Finset.univ.image a := by
      rcases hT.exists_mem _ hs with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
      exacts [⟨0, t, ht, h⟩, ⟨1, t, ht, h⟩]
    have hex : ∀ i, ∃ j ∈ t, g k j = a i := fun i =>
      Finset.mem_image.1 (hts ▸ Finset.mem_image_of_mem a (Finset.mem_univ i))
    choose a' hat ha' using hex
    obtain rfl : a = g k ∘ a' := funext fun i => (ha' i).symm
    have hwa : w ∘ g k ∘ a' = layerName v k ∘ a' := funext fun i => hw k (a' i)
    rw [hwa] at ha ⊢
    have hta : t = Finset.univ.image a' := by
      refine Finset.image_injective (hg k) (hts.trans ?_)
      rw [Finset.image_image]
    subst hta
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
      (show (P.label _).isSome from (hfaces _).1 ht.1)
    have hcard : (Finset.univ.image (prismProj S₀.numVertices ∘ a')).card ≤ 3 := by
      have h := P.card_le hx
      rw [Finset.card_image_of_injective _ hv.injective, Finset.image_image] at h
      have := x.1.isLt
      omega
    obtain ⟨p, b, hb, rfl⟩ := exists_eq_staircase hv k ha ht.2 hcard
    have hproj' :
        (Finset.univ.image (staircase p b)).image (prismProj _) = Finset.univ.image b := by
      rw [Finset.image_image, prismProj_comp_staircase, ← Finset.image_image]
      exact congrArg (Finset.image b) (image_stairProj p)
    rw [hproj'] at hx
    have hbface : Finset.univ.image b ∈ S₀.faces := hproj' ▸ ht.1
    have hbimg : (Finset.univ.image (layerName v k ∘ staircase p b)).image (· / 3) =
        Finset.univ.image (v ∘ b) := by
      rw [← Finset.image_image, hproj, hproj', Finset.image_image]
    have htop : (Prebordism.prism P).IsTop (Finset.univ.image (layerName v k ∘ staircase p b)) := by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (show ((Prebordism.prism P).label _).isSome by
        have h := (hprism k _).1 ht
        rw [Finset.image_image] at h
        exact h)
      refine ⟨l, hl, ?_⟩
      have h := (label_prism hl).2
      rw [hbimg, ← Finset.image_image] at h
      obtain rfl : l = x := Option.some_inj.1 (h.symm.trans hx)
      have h3 := P.card_le hx
      rw [Finset.card_image_of_injective _ hv.injective,
        Finset.card_image_of_injective _ hb.injective] at h3
      rw [Finset.card_image_of_injective _ ha.injective]
      have := l.1.isLt
      simp only [Finset.card_univ, Fintype.card_fin] at h3 ⊢
      omega
    rw [orient_prism htop, hbimg]
    have hfilter := card_upper_staircase v k p b ha.injective
    convert hasSimplexSign_staircase M hcl k (hg k) (hmem k) (happly k) p hb
      (hsign b (hv.comp hb) hbface) using 2
    rw [← neg_one_pow_card_stair p, ← hfilter]
    congr! 4
  · obtain ⟨y', hy', hyT⟩ := hpoint y
    have hex : (Function.extend (Fin.castAdd S₀.numVertices) y'.1 0) ∈
        (prismCylinder (m := 2) S₀).complex.stdRealization := by
      obtain ⟨s, hs, hy₀⟩ := Set.mem_iUnion₂.1 y'.2
      refine Set.mem_iUnion₂.2 ⟨_, ?_, extend_mem_closedFace (Fin.castAdd_injective _ _) hy₀⟩
      have h := map_castAdd_mem_prismFaces S₀ hs
      rwa [Finset.map_eq_image] at h
    have hz' : ∀ j, (z : Fin T.numVertices → ℝ) (g₀ j) =
        Function.extend (Fin.castAdd S₀.numVertices) y'.1 0 j :=
      apply_eq_of_comp_eq (A := S₀) (T₀ := prismCylinder (m := 2) S₀) (hg 0)
        (Fin.castAdd_injective _ _) y' ⟨_, hex⟩ z
        (fun u => (Fin.castAdd_injective _ _).extend_apply _ _ u) fun u => by
          obtain ⟨i, hi, hyu⟩ := hy' u
          refine (hz i _ ?_).trans hyu.symm
          refine (hw 0 (Fin.castAdd _ u)).trans ?_
          rw [layerName_castAdd, hi]
          rfl
    refine (happly 0 ⟨_, hex⟩ z hz').trans ?_
    rw [prismCylinder_apply, halfMap_apply, ← hyT]
    refine Eq.trans ?_ (BordismB.inEnd_cylinder_apply M (S₀.toHomeomorph y')).symm
    refine congrArg (toPrismSpace 2 _) (Prod.ext (Subtype.ext ?_) ?_)
    · rw [coe_halfParam]
      have : prismHeight (Function.extend (Fin.castAdd S₀.numVertices) y'.1 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Function.extend_apply' _ _ _
          fun ⟨a, ha⟩ => castAdd_ne_natAdd a i ha
      simp [this]
    · refine congrArg S₀.toHomeomorph (Subtype.ext (funext fun i => ?_))
      simp only [prismBase, (Fin.castAdd_injective _ _).extend_apply]
      rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => castAdd_ne_natAdd a i ha]
      exact add_zero _
  · obtain ⟨y', hy', hyT⟩ := hpoint y
    have hex : (Function.extend (Fin.natAdd S₀.numVertices) y'.1 0) ∈
        (prismCylinder (m := 2) S₀).complex.stdRealization := by
      obtain ⟨s, hs, hy₀⟩ := Set.mem_iUnion₂.1 y'.2
      refine Set.mem_iUnion₂.2 ⟨_, ?_, extend_mem_closedFace (Fin.natAdd_injective _ _) hy₀⟩
      have h := map_natAdd_mem_prismFaces S₀ hs
      rwa [Finset.map_eq_image] at h
    have hz' : ∀ j, (z : Fin T.numVertices → ℝ) (g₁ j) =
        Function.extend (Fin.natAdd S₀.numVertices) y'.1 0 j :=
      apply_eq_of_comp_eq (A := S₀) (T₀ := prismCylinder (m := 2) S₀) (hg 1)
        (Fin.natAdd_injective _ _) y' ⟨_, hex⟩ z
        (fun u => (Fin.natAdd_injective _ _).extend_apply _ _ u) fun u => by
          obtain ⟨i, hi, hyu⟩ := hy' u
          refine (hz i _ ?_).trans hyu.symm
          refine (hw 1 (Fin.natAdd _ u)).trans ?_
          rw [layerName_natAdd, hi]
          rfl
    refine (happly 1 ⟨_, hex⟩ z hz').trans ?_
    rw [prismCylinder_apply, halfMap_apply, ← hyT]
    refine Eq.trans ?_ (BordismB.outEnd_cylinder_apply M (S₀.toHomeomorph y')).symm
    refine congrArg (toPrismSpace 2 _) (Prod.ext (Subtype.ext ?_) ?_)
    · rw [coe_halfParam]
      have : prismHeight (Function.extend (Fin.natAdd S₀.numVertices) y'.1 0) = 1 := by
        refine (Finset.sum_congr rfl fun i _ =>
          (Fin.natAdd_injective _ _).extend_apply _ _ i).trans ?_
        exact (S₀.complex.realization_subset_stdSimplex y'.2).2
      simp [this]
    · refine congrArg S₀.toHomeomorph (Subtype.ext (funext fun i => ?_))
      simp only [prismBase, (Fin.natAdd_injective _ _).extend_apply]
      rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => castAdd_ne_natAdd i a ha.symm]
      exact zero_add _

end DefectTQFT.RTDefect

end
