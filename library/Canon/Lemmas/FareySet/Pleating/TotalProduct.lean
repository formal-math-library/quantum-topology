/-
The product of the shear-bend parameters of a discrete parabolic representation is one.
-/
import Canon.Lemmas.FareySet.Pleating.DoubleCount
import Mathlib.Topology.Separation.Hausdorff

/-!
# The product of all the shear-bend parameters

For parameters with normalised developing vectors the product of all the parameters is `1`
(Bonahon–Liu, Lemma 39, here without the classification of the components of representations):
its square is `1` because the links close up, and the sign is that of the parity of the crossings
in the links, which is even.

## Main result

* `FareySet.IsNormalised.prod_eq_one`.
-/

open Complex Filter Finset
open FareySet.Developing (hdet hdet_self hdet_swap IsDeveloping BaseFace vec)
open PlanarPolygon (cr chordAt angle chord NotOpposite Pierces LinkCrosses farAngles crossings)
open scoped Real Topology

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}
  {x : ι → ℂ} {W : C → ℂ × ℂ}

namespace LiftData

variable (D : LiftData T)

/-- The side `k` of the first face pierces the second or meets one of its sides. -/
def SideMeets (W : C → ℂ × ℂ) (q : D.Pair) (k : Fin 3) : Prop :=
  D.SidePierces W q k ∨ ∃ j, D.vertex q.1 k ≠ D.moved q j ∧ D.vertex q.1 k ≠ D.moved q (j + 1) ∧
    D.vertex q.1 (k + 1) ≠ D.moved q j ∧ D.vertex q.1 (k + 1) ≠ D.moved q (j + 1) ∧
    arg (cr (W (D.vertex q.1 k)) (W (D.vertex q.1 (k + 1))) (W (D.moved q j))
      (W (D.moved q (j + 1)))) = π

variable {D}

/-- A side meets finitely many translates of faces. -/
theorem finite_sideMeets (hW : IsNormalised T x W) :
    {q : D.Pair | ∃ k, D.SideMeets W q k}.Finite := by
  classical
  obtain ⟨R, hR⟩ := (Finset.univ.image fun a : Fin D.n × Fin 3 =>
    ‖hdet (W (D.vertex a.1 a.2)) (W (D.vertex a.1 (a.2 + 1)))‖).bddAbove
  have hside : ∀ (g : G) φ j,
      ‖hdet (W (g • D.vertex φ j)) (W (g • D.vertex φ (j + 1)))‖ ≤ R := fun g φ j => by
    rw [hW.norm_hdet_smul]
    exact hR (Finset.mem_image.mpr ⟨(φ, j), Finset.mem_univ _, rfl⟩)
  let V : Fin D.n × Fin 3 → Set C := fun a =>
    {c | ∃ u v w, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
      u ∉ ({D.vertex a.1 a.2, D.vertex a.1 (a.2 + 1)} : Set C) ∧
      v ∉ ({D.vertex a.1 a.2, D.vertex a.1 (a.2 + 1)} : Set C) ∧
      w ∉ ({D.vertex a.1 a.2, D.vertex a.1 (a.2 + 1)} : Set C) ∧
      ‖hdet (W u) (W v)‖ ≤ R ∧ ‖hdet (W v) (W w)‖ ≤ R ∧ ‖hdet (W w) (W u)‖ ≤ R ∧
      Pierces (W (D.vertex a.1 a.2)) (W (D.vertex a.1 (a.2 + 1))) (W u) (W v) (W w) ∧
        (c = u ∨ c = v ∨ c = w)} ∪
    {c | ∃ u v, u ≠ v ∧ u ∉ ({D.vertex a.1 a.2, D.vertex a.1 (a.2 + 1)} : Set C) ∧
      v ∉ ({D.vertex a.1 a.2, D.vertex a.1 (a.2 + 1)} : Set C) ∧ ‖hdet (W u) (W v)‖ ≤ R ∧
      arg (cr (W (D.vertex a.1 a.2)) (W (D.vertex a.1 (a.2 + 1))) (W u) (W v)) = π ∧
        (c = u ∨ c = v)}
  have hV : ∀ a, (V a).Finite := fun a => by
    have hne : D.vertex a.1 a.2 ≠ D.vertex a.1 (a.2 + 1) := (D.isCorner a.1 a.2).2.1 |> fun h =>
      (show T.IsEdge s(D.vertex a.1 a.2, D.vertex a.1 (a.2 + 1)) from h).ne
    exact (PlanarPolygon.finite_pierced hW.one_le hW.finite R hne).union
      (PlanarPolygon.finite_linked hW.one_le hW.finite R hne)
  have hsub : {q : D.Pair | ∃ k, D.SideMeets W q k} ⊆
      ⋃ s : (Fin D.n × Fin 3) × (Fin D.n × Fin 3), (fun g : G => ((s.1.1, g, s.2.1) : D.Pair)) ''
        {g | g • D.vertex s.2.1 s.2.2 ∈ V s.1 ∧ g • D.vertex s.2.1 (s.2.2 + 1) ∈ V s.1} := by
    rintro ⟨φ, g, φ'⟩ ⟨k, hk⟩
    have hinj : Function.Injective fun j => g • D.vertex φ' j :=
      (MulAction.injective g).comp (D.vertex_injective φ')
    rcases hk with hk | ⟨j, n1, n2, n3, n4, hj⟩
    · refine Set.mem_iUnion.mpr ⟨((φ, k), (φ', 0)), g, ?_, rfl⟩
      have hv : ∀ j, g • D.vertex φ' j ∉ ({D.vertex φ k, D.vertex φ (k + 1)} : Set C) := by
        intro j hj
        refine PlanarPolygon.not_pierces_of_hdet_eq_zero ?_ hk
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
        simp only [moved]
        fin_cases j <;> rcases hj with hj | hj <;> simp at hj <;> simp [hj, hdet_self]
      have h20 : ‖hdet (W (g • D.vertex φ' 2)) (W (g • D.vertex φ' 0))‖ ≤ R := hside g φ' 2
      constructor <;> refine Or.inl ⟨g • D.vertex φ' 0, g • D.vertex φ' 1, g • D.vertex φ' 2,
        hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), hv 0, hv 1, hv 2,
        hside g φ' 0, hside g φ' 1, h20, hk, ?_⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · simp only [moved] at n1 n2 n3 n4 hj
      refine Set.mem_iUnion.mpr ⟨((φ, k), (φ', j)), g, ?_, rfl⟩
      have e1 : g • D.vertex φ' j ∉ ({D.vertex φ k, D.vertex φ (k + 1)} : Set C) := by
        simp [Ne.symm n1, Ne.symm n3]
      have e2 : g • D.vertex φ' (j + 1) ∉ ({D.vertex φ k, D.vertex φ (k + 1)} : Set C) := by
        simp [Ne.symm n2, Ne.symm n4]
      have h12 : g • D.vertex φ' j ≠ g • D.vertex φ' (j + 1) :=
        hinj.ne (by revert j; intro j; intros; fin_cases j <;> decide)
      constructor <;> refine Or.inr ⟨g • D.vertex φ' j, g • D.vertex φ' (j + 1), h12, e1, e2,
        hside g φ' j, hj, ?_⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  refine (Set.finite_iUnion fun s => Set.Finite.image _ ?_).subset hsub
  refine Set.Finite.of_injOn (f := fun g : G =>
      (g • D.vertex s.2.1 s.2.2, g • D.vertex s.2.1 (s.2.2 + 1)))
    (t := V s.1 ×ˢ V s.1) (fun g hg => ⟨hg.1, hg.2⟩) ?_ ((hV _).prod (hV _))
  intro g _ g' _ e
  simp only [Prod.mk.injEq] at e
  refine (inv_mul_eq_one.mp (T.eq_one_of_smul_eq (g⁻¹ * g') _ _
    ((D.vertex_injective s.2.1).ne (?_ : s.2.2 ≠ s.2.2 + 1)) ?_ ?_))
  · exact fun h => by simp at h
  · rw [mul_smul, ← e.1, inv_smul_smul]
  · rw [mul_smul, ← e.2, inv_smul_smul]

/-- A finite symmetric set of pairs that holds all those in question. -/
theorem exists_pairs (hW : IsNormalised T x W) (K : ℕ) : ∃ L : Finset D.Pair,
    (∀ q ∈ L, ¬ (q.1 = q.2.2 ∧ q.2.1 = 1)) ∧ (∀ q ∈ L, D.flipPair q ∈ L) ∧
    (∀ q, ¬ (q.1 = q.2.2 ∧ q.2.1 = 1) → (∃ k, D.SideMeets W q k) → q ∈ L) ∧
    ∀ a (δ : ℤ) g (b : Fin D.n × Fin 3), 2 ≤ |δ| → |δ| ≤ K → g • D.apex b = D.apex a →
      g • D.fan b 0 = D.fan a δ → g • D.fan b 1 = D.fan a (δ + 1) →
        ((a.1, g, b.1) : D.Pair) ∈ L := by
  classical
  let A : Set D.Pair := {q | ¬ (q.1 = q.2.2 ∧ q.2.1 = 1) ∧ ((∃ k, D.SideMeets W q k) ∨
    ∃ a b, ∃ δ ∈ Finset.Icc (-(K : ℤ)) K, a.1 = q.1 ∧ b.1 = q.2.2 ∧
      q.2.1 • D.apex b = D.apex a ∧ q.2.1 • D.fan b 0 = D.fan a δ ∧
      q.2.1 • D.fan b 1 = D.fan a (δ + 1))}
  have hA : A.Finite := by
    refine ((finite_sideMeets hW).union (?_ : {q : D.Pair | ∃ a b,
      ∃ δ ∈ Finset.Icc (-(K : ℤ)) K, a.1 = q.1 ∧ b.1 = q.2.2 ∧ q.2.1 • D.apex b = D.apex a ∧
        q.2.1 • D.fan b 0 = D.fan a δ}.Finite)).subset ?_
    · refine (Set.finite_iUnion fun s : (Fin D.n × Fin 3) × (Fin D.n × Fin 3) =>
        (Set.Finite.image (fun g : G => ((s.1.1, g, s.2.1) : D.Pair)) (s := {g |
          g • D.apex s.2 = D.apex s.1 ∧ ∃ δ ∈ Finset.Icc (-(K : ℤ)) K,
            g • D.fan s.2 0 = D.fan s.1 δ}) ?_)).subset ?_
      · refine Set.Finite.of_injOn (f := fun g : G => g • D.fan s.2 0)
          (t := D.fan s.1 '' ↑(Finset.Icc (-(K : ℤ)) K)) ?_ ?_
          ((Finset.finite_toSet _).image _)
        · rintro g ⟨-, δ, hδ, e⟩
          exact ⟨δ, hδ, e.symm⟩
        · rintro g ⟨hg, -⟩ g' ⟨hg', -⟩ e
          simp only at e
          refine inv_mul_eq_one.mp (T.eq_one_of_smul_eq (g⁻¹ * g') _ _
            (D.isEdge_fan s.2 0).ne ?_ ?_)
          · rw [mul_smul, hg', ← hg, inv_smul_smul]
          · rw [mul_smul, ← e, inv_smul_smul]
      · rintro ⟨φ, g, φ'⟩ ⟨a, b, δ, hδ, ha, hb, h1, h2⟩
        exact Set.mem_iUnion.mpr ⟨(a, b), g, ⟨h1, δ, hδ, h2⟩, by simp [ha, hb]⟩
    · rintro q ⟨-, h | ⟨a, b, δ, hδ, h1, h2, h3, h4, -⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, b, δ, hδ, h1, h2, h3, h4⟩
  refine ⟨(hA.union (hA.image D.flipPair)).toFinset, fun q hq => ?_, fun q hq => ?_,
    fun q hv hq => ?_, fun a δ g b h2 hK h1 e0 e1 => ?_⟩
  · rw [Set.Finite.mem_toFinset] at hq
    rcases hq with hq | ⟨q', hq', rfl⟩
    · exact hq.1
    · rintro ⟨h1, h2⟩
      exact hq'.1 ⟨h1.symm, inv_eq_one.mp h2⟩
  · rw [Set.Finite.mem_toFinset] at hq ⊢
    rcases hq with hq | ⟨q', hq', rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩
    · exact Or.inl (by rwa [D.flipPair_flipPair])
  · rw [Set.Finite.mem_toFinset]
    exact Or.inl ⟨hv, Or.inl hq⟩
  · rw [Set.Finite.mem_toFinset]
    refine Or.inl ⟨?_, Or.inr ⟨a, b, δ, Finset.mem_Icc.mpr (abs_le.mp hK), rfl, rfl, h1, e0, e1⟩⟩
    rintro ⟨hab, hg⟩
    simp only at hab hg
    subst hg
    rw [one_smul] at h1 e0
    obtain rfl : b = a :=
      Prod.ext hab.symm (D.vertex_injective a.1 (by simpa [apex, ← hab] using h1))
    have := D.fan_injective b e0
    rw [← this, abs_zero] at h2
    omega

/-- A listed pair places the segments of finitely many steps. -/
theorem finite_fan_eq (L : Finset D.Pair) : {s : (Fin D.n × Fin 3) × ℤ | ∃ g b,
    ((s.1.1, g, b) : D.Pair) ∈ L ∧ ∃ k, g • D.fan (b, k) 0 = D.fan s.1 s.2}.Finite := by
  classical
  let V : Finset C :=
    (L ×ˢ (univ : Finset (Fin 3))).image fun t => t.1.2.1 • D.fan (t.1.2.2, t.2) 0
  refine ((Finset.univ.finite_toSet).biUnion fun a (_ : a ∈ (univ : Finset (Fin D.n × Fin 3))) =>
    ((V.finite_toSet.preimage (D.fan_injective a).injOn).image fun δ => (a, δ))).subset ?_
  rintro ⟨a, δ⟩ ⟨g, b, hL, k, e⟩
  exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ a))
    ⟨δ, Finset.mem_image.mpr ⟨((a.1, g, b), k),
      Finset.mem_product.mpr ⟨hL, Finset.mem_univ _⟩, e⟩, rfl⟩

/-- The quadruples of cusps whose cross-ratios are to be generic. -/
def quads [DecidableEq C] (K : ℕ) (L : Finset D.Pair) : Finset (C × C × C × C) :=
  ((L ×ˢ (univ : Finset (Fin 3 × Fin 3))).image fun s =>
      (D.vertex s.1.1 s.2.1, D.vertex s.1.1 (s.2.1 + 1), D.moved s.1 s.2.2,
        D.moved s.1 (s.2.2 + 1))).filter
    (fun q => q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2) ∪
  ((univ ×ˢ Finset.Icc 2 (K + 1)).image fun s : (Fin D.n × Fin 3) × ℕ =>
      (D.apex s.1, D.fan s.1 s.2, D.fan s.1 0, D.fan s.1 1)) ∪
  ((univ ×ˢ Finset.Icc 1 K).image fun s : (Fin D.n × Fin 3) × ℕ =>
      (D.apex s.1, D.fan s.1 0, D.fan s.1 s.2, D.fan s.1 (s.2 + 1)))

/-- The quadruples are pairs of edges without a common end. -/
theorem quads_spec [DecidableEq C] {K : ℕ} {L : Finset D.Pair} {q : C × C × C × C}
    (hq : q ∈ D.quads K L) : T.IsEdge s(q.1, q.2.1) ∧ T.IsEdge s(q.2.2.1, q.2.2.2) ∧
      q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 := by
  have := T.isFareyAction
  simp only [quads, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, Finset.mem_Icc, and_true, true_and] at hq
  rcases hq with (⟨⟨s, -, rfl⟩, h⟩ | ⟨s, hd, rfl⟩) | ⟨s, hd, rfl⟩
  · exact ⟨(D.isCorner _ _).2.1, (T.isEdge_smul_iff _).mpr (D.isCorner _ _).2.1, h⟩
  · have hf := (D.fan_injective s.1)
    have hc := D.isCorner_fan s.1 0
    rw [zero_add] at hc
    exact ⟨D.isEdge_fan _ _, hc.2.2.1, (D.isEdge_fan _ _).ne, (D.isEdge_fan _ _).ne,
      hf.ne (by omega), hf.ne (by omega)⟩
  · have hf := (D.fan_injective s.1)
    exact ⟨D.isEdge_fan _ _, (D.isCorner_fan s.1 _).2.2.1, (D.isEdge_fan _ _).ne,
      (D.isEdge_fan _ _).ne, hf.ne (by omega), hf.ne (by omega)⟩

section Nearby

variable {B : BaseFace T}

/-- Different cusps develop to different points at the given parameters. -/
theorem hdet_vec_ne_zero_of_ne (hW : IsNormalised T x W) {u v : C} (huv : u ≠ v) :
    hdet (vec B x u) (vec B x v) ≠ 0 := by
  obtain ⟨μ, l, hμ, hl, heq⟩ := Developing.exists_hdet_eq hW.ne_zero hW.developing
    (Developing.isDeveloping_vec (B := B) hW.ne_zero)
  rw [heq]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero hμ (hl u)) (hl v)) fun h => ?_
  have := hW.one_le u v huv
  rw [h, norm_zero] at this
  linarith

/-- The determinants of developing vectors vary continuously. -/
theorem continuousAt_hdet_vec (y : ι → ℂ) (u v : C) :
    ContinuousAt (fun y => hdet (vec B y u) (vec B y v)) y :=
  have h := fun c => (Developing.continuous_vec (B := B) c).continuousAt (x := y)
  ((h u).fst.mul (h v).snd).sub ((h u).snd.mul (h v).fst)

/-- The shapes of the links at the given parameters are those of the normalised vectors. -/
theorem linkChord_div_vec (hW : IsNormalised T x W) (a : Fin D.n × Fin 3) (i j k m : ℤ) :
    D.linkChord (vec B x) a i j / D.linkChord (vec B x) a k m =
      D.linkChord W a i j / D.linkChord W a k m := by
  obtain ⟨μ, l, hμ, hl, heq⟩ := Developing.exists_hdet_eq hW.ne_zero hW.developing
    (Developing.isDeveloping_vec (B := B) hW.ne_zero)
  simp only [linkChord, Developing.chordAt_eq hμ hl heq]
  exact mul_div_mul_left _ _ (by simp [hμ, hl])

/-- A ratio of chords that points forward varies continuously. -/
theorem continuousAt_linkChord_div (hW : IsNormalised T x W) (a : Fin D.n × Fin 3) {i j k m : ℤ}
    (h : 0 < (D.linkChord W a i j / D.linkChord W a k m).re) :
    ContinuousAt (fun y => D.linkChord (vec B y) a i j / D.linkChord (vec B y) a k m) x ∧
      0 < (D.linkChord (vec B x) a i j / D.linkChord (vec B x) a k m).re := by
  rw [← linkChord_div_vec hW (B := B)] at h
  have hl : ∀ i j, ContinuousAt (fun y => D.linkChord (vec B y) a i j) x := fun i j =>
    (continuousAt_hdet_vec x _ _).div
      ((continuousAt_hdet_vec x _ _).mul (continuousAt_hdet_vec x _ _))
      (mul_ne_zero (hdet_vec_ne_zero_of_ne hW (D.isEdge_fan a i).ne)
        (hdet_vec_ne_zero_of_ne hW (D.isEdge_fan a j).ne))
  have hne : D.linkChord (vec B x) a k m ≠ 0 := fun e => by simp [e] at h
  exact ⟨(hl i j).div (hl k m) hne, h⟩

/-- The far angles vary continuously and vanish at the given parameters. -/
theorem farAngles_vec (hW : IsNormalised T x W) {K : ℕ}
    (f0 : ∀ a, 0 < (D.linkChord W a 0 (K + 1) / D.linkChord W a 0 K).re ∧
      |arg (D.linkChord W a 0 (K + 1) / D.linkChord W a 0 K)| < π / (2 * (D.n * 3 + 1)))
    (f1 : ∀ a, 0 < (D.linkChord W a 1 (K + 1) / D.linkChord W a 0 (K + 1)).re ∧
      |arg (D.linkChord W a 1 (K + 1) / D.linkChord W a 0 (K + 1))| < π / (2 * (D.n * 3 + 1))) :
    ContinuousAt (fun y => farAngles (D.link (vec B y)) K) x ∧
      farAngles (D.link (vec B x)) K = 0 := by
  have := hW.ne_zero
  constructor
  · refine tendsto_finsetSum _ fun a _ => ?_
    have key : ∀ {i j k m : ℤ}, 0 < (D.linkChord W a i j / D.linkChord W a k m).re →
        ContinuousAt (fun y => angle (chord (D.link (vec B y) a) k m)
          (chord (D.link (vec B y) a) i j)) x := by
      intro i j k m h
      obtain ⟨hc, hre⟩ := continuousAt_linkChord_div hW a (B := B) h
      have hc' : ContinuousAt (fun y => D.linkChord (vec B y) a i j / D.linkChord (vec B y) a k m) x :=
        hc
      refine (ContinuousAt.comp (g := arg)
        (f := fun y => D.linkChord (vec B y) a i j / D.linkChord (vec B y) a k m)
        (continuousAt_arg (Or.inl hre)) hc').congr ?_
      have hd : ∀ i, ∀ᶠ y in 𝓝 x, hdet (vec B y (D.apex a)) (vec B y (D.fan a i)) ≠ 0 := fun i =>
        (continuousAt_hdet_vec x _ _).eventually_ne
          (hdet_vec_ne_zero_of_ne hW (D.isEdge_fan a i).ne)
      filter_upwards [hd 0, hd i, hd j, hd k, hd m] with y h0 hi hj hk hm
      have e : ∀ {u v}, hdet (vec B y (D.apex a)) (vec B y (D.fan a u)) ≠ 0 →
          hdet (vec B y (D.apex a)) (vec B y (D.fan a v)) ≠ 0 →
          chord (D.link (vec B y) a) u v = D.linkChord (vec B y) a u v := fun {u v} hu hv => by
        rw [chord, LiftData.link, LiftData.link, sub_eq_iff_eq_add, LiftData.linkChord,
          LiftData.linkChord, LiftData.linkChord, add_comm]
        exact (PlanarPolygon.chordAt_add h0 hu hv).symm
      simp only [Function.comp_apply, angle, e hi hj, e hk hm]
    exact (key (f1 a).1).add (key (f0 a).1)
  · have e : farAngles (D.link (vec B x)) K = farAngles (D.link W) K := by
      simp only [farAngles, angle, linkChord_eq (Developing.isDeveloping_vec (B := B) this),
        linkChord_eq hW.developing, linkChord_div_vec hW]
    rw [e]
    refine farAngles_eq_zero hW (fun a => ?_) fun a => ⟨?_, ?_⟩
    · have h2 := add_lt_add (f1 a).2 (f0 a).2
      have : π / (2 * (D.n * 3 + 1 : ℝ)) + π / (2 * (D.n * 3 + 1)) = π / (D.n * 3 + 1) := by
        field_simp; ring
      simpa only [angle] using h2.trans_eq this
    · intro h; have := (f0 a).1; simp [h] at this
    · intro h; have := (f1 a).1; simp [h] at this

/-- A side that meets no side and pierces nothing still pierces nothing nearby. -/
theorem eventually_sideMeets (hW : IsNormalised T x W) (q : D.Pair) (k : Fin 3) :
    ∀ᶠ y in 𝓝 x, D.SidePierces (vec B y) q k → D.SideMeets W q k := by
  by_cases hm : D.SideMeets W q k
  · exact Eventually.of_forall fun y _ => hm
  by_cases hv : ∃ j, D.vertex q.1 k = D.moved q j ∨ D.vertex q.1 (k + 1) = D.moved q j
  · refine Eventually.of_forall fun y hy => absurd hy ?_
    obtain ⟨j, hj⟩ := hv
    refine PlanarPolygon.not_pierces_of_hdet_eq_zero ?_
    fin_cases j <;> rcases hj with hj | hj <;> simp at hj <;> simp [hj, hdet_self]
  push Not at hv
  simp only [SideMeets, not_or, not_exists] at hm
  obtain ⟨μ, l, hμ, hl, heq⟩ := Developing.exists_hdet_eq hW.ne_zero hW.developing
    (Developing.isDeveloping_vec (B := B) hW.ne_zero)
  have harg : ∀ j, arg (cr (vec B x (D.vertex q.1 k)) (vec B x (D.vertex q.1 (k + 1)))
      (vec B x (D.moved q j)) (vec B x (D.moved q (j + 1)))) ≠ π := fun j h => by
    rw [Developing.cr_eq hμ hl heq] at h
    exact hm.2 j ⟨(hv j).1, (hv _).1, (hv j).2, (hv _).2, h⟩
  have hc : ∀ c, ContinuousAt (fun y => vec B y c) x := fun c =>
    (Developing.continuous_vec c).continuousAt
  have hd : ∀ {u v : C}, u ≠ v → hdet (vec B x u) (vec B x v) ≠ 0 := hdet_vec_ne_zero_of_ne hW
  exact (PlanarPolygon.eventually_not_pierces (hc _) (hc _) (hc _) (hc _) (hc _)
    (fun h => hm.1 ((Developing.pierces_iff hμ hl heq _ _ _ _ _).mp h))
    (hd (hv 0).1) (hd (hv 1).1) (hd (hv 2).1) (hd (hv 0).2) (hd (hv 1).2) (hd (hv 2).2)
    (harg 0) (harg 1) (harg 2)).mono fun y hy h => absurd h hy

/-- Segments with chords pointing one way still do not cross nearby. -/
theorem eventually_not_crossesAt (hW : IsNormalised T x W) {a : Fin D.n × Fin 3} {δ : ℤ}
    (r1 : 0 < (D.linkChord W a 1 δ / D.linkChord W a 0 δ).re)
    (r2 : 0 < (D.linkChord W a 0 (δ + 1) / D.linkChord W a 0 δ).re)
    (r3 : 0 < (D.linkChord W a 1 (δ + 1) / D.linkChord W a 1 δ).re)
    (r4 : 0 < (D.linkChord W a 0 (δ + 1) / D.linkChord W a 1 (δ + 1)).re) :
    ∀ᶠ y in 𝓝 x, ¬ D.CrossesAt (vec B y) a δ := by
  have hr : ∀ {i j k m : ℤ}, 0 < (D.linkChord W a i j / D.linkChord W a k m).re →
      ∀ᶠ y in 𝓝 x, 0 < (D.linkChord (vec B y) a i j / D.linkChord (vec B y) a k m).re := by
    intro i j k m h
    obtain ⟨hc, hre⟩ := continuousAt_linkChord_div hW a (B := B) h
    exact (continuous_re.continuousAt.comp hc).eventually (lt_mem_nhds hre)
  have hd : ∀ i, ∀ᶠ y in 𝓝 x, hdet (vec B y (D.apex a)) (vec B y (D.fan a i)) ≠ 0 := fun i =>
    (continuousAt_hdet_vec x _ _).eventually_ne
      (hdet_vec_ne_zero_of_ne hW (D.isEdge_fan a i).ne)
  filter_upwards [hr r1, hr r3, hr r4, hr r2, hd 0, hd 1, hd δ, hd (δ + 1)]
    with y h1 h2 h3 h4 v0 v1 vd vd'
  refine PlanarPolygon.not_cellCross_of_re_pos ?_ h1 h2 h3 ?_
  · rw [← PlanarPolygon.chordAt_add v0 v1 vd, ← PlanarPolygon.chordAt_add v0 v1 vd']
    ring
  · rw [← inv_div, inv_re]
    refine div_pos h4 (normSq_pos.mpr fun e => ?_)
    simp only [linkChord] at h4
    rw [e] at h4
    simp at h4

/-- At generic parameters the arguments add up to half the far angles and whole turns. -/
theorem exists_sum_arg_eq [Fintype ι] {y : ι → ℂ} {Z : C → ℂ × ℂ} (hy : ∀ i, y i ≠ 0)
    (hZ : IsDeveloping T y Z) {K : ℕ} (hK : 2 ≤ K) (hargy : ∀ i, arg (y i) ≠ π)
    (hne : ∀ a, ∀ d ∈ Finset.Icc 1 (K + 1), hdet (Z (D.fan a 0)) (Z (D.fan a d)) ≠ 0 ∧
      (2 ≤ d → hdet (Z (D.fan a 1)) (Z (D.fan a d)) ≠ 0))
    (hh : ∀ a (d : ℕ), 2 ≤ d → d ≤ K + 1 →
      arg (cr (Z (D.apex a)) (Z (D.fan a d)) (Z (D.fan a 0)) (Z (D.fan a 1))) ≠ π)
    (hg : ∀ a (d : ℕ), 1 ≤ d → d ≤ K →
      arg (cr (Z (D.apex a)) (Z (D.fan a 0)) (Z (D.fan a d)) (Z (D.fan a (d + 1)))) ≠ π)
    (heven : Even (crossings (D.link Z) K)) :
    ∃ j : ℤ, ∑ i, arg (y i) = farAngles (D.link Z) K / 2 + j * (2 * π) := by
  have hne' : ∀ {u v w : ℂ × ℂ}, hdet v w ≠ 0 → hdet u v ≠ 0 → hdet u w ≠ 0 →
      chordAt u v w ≠ 0 := fun h h' h'' => div_ne_zero h (mul_ne_zero h' h'')
  have hv : ∀ a i, hdet (Z (D.apex a)) (Z (D.fan a i)) ≠ 0 := hdet_apex_fan_ne_zero hZ
  have hP : ∀ a i j k m, angle (chord (D.link Z (D.next a)) i j) (chord (D.link Z (D.next a)) k m) =
      angle (chord (D.link Z a) (i + 1) (j + 1)) (chord (D.link Z a) (k + 1) (m + 1)) := by
    intro a i j k m
    obtain ⟨g, hgv, hfan⟩ := D.exists_smul_fan a
    obtain ⟨ν, n, hν, hn, hnu⟩ :=
      Developing.exists_hdet_eq hy hZ (Developing.isDeveloping_comp_smul hZ g)
    simp only [linkChord_eq hZ, linkChord]
    rw [← Developing.angle_eq hν hn hnu]
    simp only [apex, hgv, hfan]
  have hh' : ∀ a (d : ℕ), 2 ≤ d → d ≤ K + 1 →
      NotOpposite (chord (D.link Z a) 0 d) (chord (D.link Z a) 1 d) := by
    intro a d h2 hd
    have hd' : d ∈ Finset.Icc 1 (K + 1) := Finset.mem_Icc.mpr ⟨by omega, hd⟩
    simp only [linkChord_eq hZ, linkChord]
    refine ⟨hne' (hne a d hd').1 (hv a 0) (hv a d),
      hne' ((hne a d hd').2 h2) (hv a 1) (hv a d), ?_⟩
    rw [angle, PlanarPolygon.chordAt_div_chordAt (hv a d)]
    exact hh a d h2 hd
  have hg' : ∀ a (d : ℕ), 1 ≤ d → d ≤ K →
      NotOpposite (chord (D.link Z a) 0 d) (chord (D.link Z a) 0 (d + 1)) := by
    intro a d h1 hd
    have c1 := (hne a d (Finset.mem_Icc.mpr ⟨h1, by omega⟩)).1
    have c2 := (hne a (d + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
    push_cast at c2
    simp only [linkChord_eq hZ, linkChord]
    refine ⟨hne' c1 (hv a 0) (hv a d), hne' c2 (hv a 0) (hv a (d + 1)), ?_⟩
    have e : chordAt (Z (D.apex a)) (Z (D.fan a 0)) (Z (D.fan a (d + 1))) /
        chordAt (Z (D.apex a)) (Z (D.fan a 0)) (Z (D.fan a d)) =
        cr (Z (D.apex a)) (Z (D.fan a 0)) (Z (D.fan a d)) (Z (D.fan a (d + 1))) := by
      have := hv a 0
      have := hv a d
      have := hv a (d + 1)
      simp only [chordAt, cr]
      field_simp
    rw [angle, e]
    exact hg a d h1 hd
  have hturn : ∀ a, NotOpposite (chord (D.link Z a) 0 1) (chord (D.link Z a) 1 2) := by
    intro a
    have e := link_div_eq hZ a
    simp only [linkChord_eq hZ]
    refine ⟨linkChord_zero_one_ne_zero hZ a,
      fun h => hy _ (e.symm.trans (by rw [h, zero_div])), ?_⟩
    rw [angle, e]
    exact hargy _
  obtain ⟨m, hm, hpar⟩ := PlanarPolygon.exists_turns_eq D.next hK hP hh' hg' hturn
  simp only [linkChord_eq hZ, angle, link_div_eq hZ] at hm
  rw [Equiv.sum_comp D.lastSide fun b => arg (y (D.sideLabel b)),
    D.sum_sideLabel fun i => arg (y i), two_nsmul] at hm
  obtain ⟨j, rfl⟩ := hpar.mpr heven
  push_cast at hm
  exact ⟨j, by linarith⟩

end Nearby

end LiftData

namespace IsNormalised

open LiftData

/-- **The product of all the parameters is one.** -/
theorem prod_eq_one [Fintype ι] (D : LiftData T) (hW : IsNormalised T x W) : ∏ i, x i = 1 := by
  classical
  obtain ⟨B⟩ := Developing.nonempty_baseFace T
  -- how far apart
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ w : ℂ, ‖w - 1‖ < ε →
      0 < w.re ∧ |arg w| < π / (2 * (D.n * 3 + 1)) := by
    have h1 : ∀ᶠ w : ℂ in 𝓝 1, 0 < w.re ∧ |arg w| < π / (2 * (D.n * 3 + 1)) := by
      refine ((continuous_re.tendsto 1).eventually (lt_mem_nhds (by simp))).and ?_
      refine ((continuousAt_arg (by simp : (1 : ℂ) ∈ slitPlane)).abs.tendsto.eventually
        (gt_mem_nhds ?_))
      simp only [arg_one, abs_zero]
      positivity
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp h1
    exact ⟨ε, hε, fun w hw => h (by rwa [dist_eq_norm])⟩
  obtain ⟨K, hK, hfarK⟩ := LiftData.exists_far (D := D) hW hε
  obtain ⟨L, hvalid, hflip, hmeet, hnear⟩ := LiftData.exists_pairs (D := D) hW K
  have hfun := LiftData.farAngles_vec (D := D) (B := B) hW
    (fun a => hε' _ (hfarK a K (by simp)).2.1) (fun a => hε' _ (hfarK a K (by simp)).2.2.2.2)
  have hd : ∀ {u v : C}, u ≠ v → ∀ᶠ y in 𝓝 x, hdet (vec B y u) (vec B y v) ≠ 0 := fun huv =>
    (LiftData.continuousAt_hdet_vec x _ _).eventually_ne (LiftData.hdet_vec_ne_zero_of_ne hW huv)
  have hnz : ∀ᶠ y in 𝓝 x, (∀ i, y i ≠ 0) ∧
      (∀ q ∈ L, ∀ i j, D.vertex q.1 i ≠ D.moved q j →
        hdet (vec B y (D.vertex q.1 i)) (vec B y (D.moved q j)) ≠ 0) ∧
      ∀ a, ∀ d ∈ Finset.Icc 1 (K + 1),
        hdet (vec B y (D.fan a 0)) (vec B y (D.fan a d)) ≠ 0 ∧
        (2 ≤ d → hdet (vec B y (D.fan a 1)) (vec B y (D.fan a d)) ≠ 0) := by
    refine (eventually_all.mpr fun i =>
      (continuous_apply i).continuousAt.eventually_ne (hW.ne_zero i)).and
      (((eventually_all_finset L).mpr fun q _ => eventually_all.mpr fun i => eventually_all.mpr
        fun j => ?_).and (eventually_all.mpr fun a => (eventually_all_finset _).mpr fun d hd' => ?_))
    · by_cases h : D.vertex q.1 i = D.moved q j
      · exact Eventually.of_forall fun y h' => absurd h h'
      · exact (hd h).mono fun y hy _ => hy
    · have := (Finset.mem_Icc.mp hd').1
      refine (hd ((D.fan_injective a).ne (by omega))).and ?_
      by_cases h2 : 2 ≤ d
      · exact (hd ((D.fan_injective a).ne (by omega))).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h => absurd h h2
  -- the pairs that are reached from the listed ones
  choose opp nb hnb hnb1 hnb2 using D.exists_smul_side
  let next' : D.Pair × Fin 3 → D.Pair × Fin 3 := fun s =>
    (((nb (s.1.1, s.2)).1, (opp (s.1.1, s.2))⁻¹ * s.1.2.1, s.1.2.2), (nb (s.1.1, s.2)).2)
  have hstable : ∀ᶠ y in 𝓝 x, ∀ s ∈ (L ×ˢ (univ : Finset (Fin 3))).image next',
      D.SidePierces (vec B y) s.1 s.2 → D.SideMeets W s.1 s.2 :=
    (eventually_all_finset _).mpr fun s _ => LiftData.eventually_sideMeets hW s.1 s.2
  let far : Set ((Fin D.n × Fin 3) × ℤ) := {s | (K : ℤ) < |s.2| ∧ ∃ g b,
    ((s.1.1, g, b) : D.Pair) ∈ L ∧ ∃ k, g • D.fan (b, k) 0 = D.fan s.1 s.2}
  have hfar_fin : far.Finite := (LiftData.finite_fan_eq L).subset fun s hs => hs.2
  have hfarev : ∀ᶠ y in 𝓝 x, ∀ s ∈ far, ¬ D.CrossesAt (vec B y) s.1 s.2 := by
    refine hfar_fin.eventually_all.mpr fun s hs => ?_
    obtain ⟨r1, r2, r3, r4, -⟩ := hfarK s.1 s.2 hs.1.le
    exact LiftData.eventually_not_crossesAt hW (hε' _ r1).1 (hε' _ r2).1 (hε' _ r3).1 (hε' _ r4).1
  have hgen := Developing.frequently_generic (B := B) (x₀ := x) (D.quads K L)
    (fun q hq => LiftData.quads_spec hq) fun q hq => by
      obtain ⟨-, -, h1, h2, h3, h4⟩ := LiftData.quads_spec hq
      exact mul_ne_zero (LiftData.hdet_vec_ne_zero_of_ne hW h2)
        (LiftData.hdet_vec_ne_zero_of_ne hW h3)
  let sign : (ι → ℂ) → ℂ := fun y => ∏ i, y i / ‖y i‖
  have hgood : ∃ᶠ y in 𝓝 x,
      sign y = Complex.exp (((farAngles (D.link (vec B y)) K / 2 : ℝ) : ℂ) * I) := by
    refine (hgen.and_eventually (hnz.and (hstable.and hfarev))).mono ?_
    rintro y ⟨⟨hargy, hq⟩, ⟨hy, hyne, hyfan⟩, hst, hfy⟩
    have hZy : IsDeveloping T y (vec B y) := Developing.isDeveloping_vec hy
    have hcr : ∀ q ∈ L, ∀ i j, D.vertex q.1 i ≠ D.moved q j →
        D.vertex q.1 i ≠ D.moved q (j + 1) → D.vertex q.1 (i + 1) ≠ D.moved q j →
        D.vertex q.1 (i + 1) ≠ D.moved q (j + 1) →
        arg (cr (vec B y (D.vertex q.1 i)) (vec B y (D.vertex q.1 (i + 1)))
          (vec B y (D.moved q j)) (vec B y (D.moved q (j + 1)))) ≠ π := by
      intro q hqL i j h1 h2 h3 h4
      refine hq (D.vertex q.1 i, D.vertex q.1 (i + 1), D.moved q j, D.moved q (j + 1)) ?_
      simp only [LiftData.quads, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      exact Or.inl (Or.inl ⟨⟨(q, i, j), Finset.mem_product.mpr ⟨hqL, Finset.mem_univ _⟩, rfl⟩,
        h1, h2, h3, h4⟩)
    have hside : ∀ q ∈ L, ∀ k, D.SidePierces (vec B y) q k → ∀ (h : G) (b : Fin D.n × Fin 3),
        h • D.vertex b.1 (b.2 + 1) = D.vertex q.1 k →
        h • D.vertex b.1 b.2 = D.vertex q.1 (k + 1) →
          ((b.1, h⁻¹ * q.2.1, q.2.2) : D.Pair) ∈ L := by
      intro q hqL k hp h b e1 e2
      obtain ⟨rfl, rfl⟩ :=
        D.smul_side_unique (q.1, k) h (opp (q.1, k)) b (nb (q.1, k)) e1 e2 (hnb1 _) (hnb2 _)
      have hp' : D.SidePierces (vec B y) (next' (q, k)).1 (next' (q, k)).2 := by
        simp only [LiftData.SidePierces, LiftData.moved, next'] at hp ⊢
        rw [← pierces_smul_iff hy hZy (opp (q.1, k)), hnb1, hnb2]
        simp only [← mul_smul, mul_inv_cancel_left]
        exact hp.reverse
      refine hmeet (next' (q, k)).1 ?_ ⟨_, hst (next' (q, k))
        (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hqL, Finset.mem_univ _⟩)) hp'⟩
      rintro ⟨h1, h2⟩
      refine PlanarPolygon.not_pierces_of_hdet_eq_zero ?_ hp'
      simp only [next'] at h1 h2
      simp only [LiftData.moved, next', h2, one_smul, ← h1]
      generalize (nb (q.1, k)).2 = t
      fin_cases t <;> simp [hdet_self]
    have heven := LiftData.even_crossings hy hZy hvalid hflip hside hyne hcr hnear
      (fun a δ g b hδ hL e0 _ => hfy (a, δ) ⟨hδ, g, b.1, hL, b.2, e0⟩)
    obtain ⟨j, e⟩ := LiftData.exists_sum_arg_eq hy hZy hK hargy hyfan
      (fun a d h2 hd => hq (D.apex a, D.fan a d, D.fan a 0, D.fan a 1) (by
        simp only [LiftData.quads, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨(a, d),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨h2, hd⟩⟩, rfl⟩)))
      (fun a d h1 hd => hq (D.apex a, D.fan a 0, D.fan a d, D.fan a (d + 1)) (by
        simp only [LiftData.quads, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨(a, d),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨h1, hd⟩⟩, rfl⟩)) heven
    calc sign y = Complex.exp (∑ i, ((arg (y i) : ℝ) : ℂ) * I) := by
          rw [Complex.exp_sum]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [div_eq_iff (by simp [hy i]), mul_comm, Complex.norm_mul_exp_arg_mul_I]
      _ = Complex.exp (((farAngles (D.link (vec B y)) K / 2 : ℝ) : ℂ) * I +
            (j : ℂ) * (2 * π * I)) := by
          congr 1
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, e]
          push_cast
          ring
      _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h1 : Tendsto sign (𝓝 x) (𝓝 (sign x)) :=
    tendsto_finsetProd _ fun i _ => ((continuous_apply i).tendsto x).div
      ((continuous_ofReal.comp (continuous_norm.comp (continuous_apply i))).tendsto x)
      (by simp [hW.ne_zero i])
  have h2 : Tendsto (fun y => Complex.exp (((farAngles (D.link (vec B y)) K / 2 : ℝ) : ℂ) * I))
      (𝓝 x) (𝓝 1) := by
    have := (Complex.continuous_exp.continuousAt.comp
      ((continuous_ofReal.continuousAt.comp (hfun.1.div_const 2)).mul
        (continuousAt_const (y := I)))).tendsto
    simpa [hfun.2, Function.comp_def] using this
  have e := tendsto_nhds_unique_of_frequently_eq h1 h2 hgood
  simp only [sign, Finset.prod_div_distrib, ← Complex.ofReal_prod, ← norm_prod,
    D.norm_prod_eq_one hW, Complex.ofReal_one, div_one] at e
  exact e

end IsNormalised

end FareySet
