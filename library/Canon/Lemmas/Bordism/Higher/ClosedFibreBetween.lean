import Canon.Bordism.Higher.Comparison
import Canon.Bordism.Higher.Structured
import Canon.HigherCat.Adjoints
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.StrSimplex

/-!
# A closed fibre keeps a 1-morphism away from its source and target

If the fibre of a 1-morphism of bordisms cut along two directions over the midpoint of its
interval in the second direction is a closed manifold, the 1-morphism has no points over its two
intervals in the first direction: a point there would spread over the whole open interval, and
the fibre would not be compact.

## Main results

* `HigherBord.between_of_isEmbeddedClosedManifold`.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat
open scoped Manifold ContDiff

namespace HigherBord

/-- A family cut along two directions, with a single interval in the second one, that has a point
over the closed interval `j` of the first direction over a parameter `s` has, over every height in
the second direction's box, a point over every height of the open interval. -/
theorem PBordSimplex.exists_mem_of_mem_interval {r n l : ℕ} {k : Fin (1 + 1) → ℕ} (hk : k 1 = 0)
    (σ : PBordSimplex r n (1 + 1) k l) (j : Fin (k 0 + 1)) {x : Total r (1 + 1) l} (hx : x ∈ σ.M)
    (h1 : (σ.I 0).a j x.2.2 ≤ x.2.1 0) (h2 : x.2.1 0 ≤ (σ.I 0).b j x.2.2) (t u : ℝ)
    (ht : (σ.I 0).a j x.2.2 < t ∧ t < (σ.I 0).b j x.2.2)
    (hu : (σ.I 1).a 0 x.2.2 < u ∧ u < (σ.I 1).b 0 x.2.2) :
    ∃ y ∈ σ.M, y.2.1 0 = t ∧ y.2.1 1 = u ∧ y.2.2 = x.2.2 := by
  have h0 : ∀ i : Fin (k 1 + 1), i = 0 := fun i => Fin.ext (by
    have := i.2
    simp only [Fin.val_zero]
    omega)
  let k' : Fin (1 + 1) → ℕ := fun _ => 0
  let g : ∀ i : Fin (1 + 1), Fin (k' i + 1) →o Fin (k i + 1) := fun i =>
    OrderHom.const _ (if hi : i = 0 then hi ▸ j else 0)
  have hg0 : ∀ e, g 0 e = j := fun e => by simp [g]
  have hbox : ∀ (v w : ℝ) (s : ExtSimplex l),
      ((fun i : Fin (1 + 1) => if i = 0 then v else w, s) : (Fin (1 + 1) → ℝ) × ExtSimplex l) ∈
          boxFamily (σ.reindex g).I ↔
        ((σ.I 0).a j s < v ∧ v < (σ.I 0).b j s) ∧ ((σ.I 1).a 0 s < w ∧ w < (σ.I 1).b 0 s) := by
    intro v w s
    constructor
    · intro h
      have h₀ := h 0
      have h₁ := h 1
      change (σ.I 0).a (g 0 0) s < v ∧ v < (σ.I 0).b (g 0 _) s at h₀
      change (σ.I 1).a (g 1 0) s < w ∧ w < (σ.I 1).b (g 1 _) s at h₁
      rw [hg0, hg0] at h₀
      rw [h0 (g 1 0), h0 (g 1 (Fin.last (k' 1)))] at h₁
      exact ⟨h₀, h₁⟩
    · rintro ⟨hv, hw⟩ i
      fin_cases i
      · change (σ.I 0).a (g 0 0) s < v ∧ v < (σ.I 0).b (g 0 _) s
        rw [hg0, hg0]
        exact hv
      · change (σ.I 1).a (g 1 0) s < w ∧ w < (σ.I 1).b (g 1 _) s
        rw [h0 (g 1 0), h0 (g 1 (Fin.last (k' 1)))]
        exact hw
  have hx1 : (σ.I 1).a 0 x.2.2 < x.2.1 1 ∧ x.2.1 1 < (σ.I 1).b 0 x.2.2 := by
    have hb := σ.subset_box x hx 1
    rw [h0 (Fin.last (k 1))] at hb
    exact hb
  -- a point of the family over the open interval
  obtain ⟨z, hz⟩ : ((σ.reindex g).M).Nonempty := by
    let m := ((σ.I 0).a j x.2.2 + (σ.I 0).b j x.2.2) / 2
    have hlt := (σ.I 0).lt j x.2.2
    let q : ℝ → ({i : Fin (1 + 1) // 0 ≤ i} → ℝ) × ExtSimplex l := fun c =>
      (fun i => x.2.1 i.1 + c * (if i.1 = 0 then m - x.2.1 0 else 0), x.2.2)
    have hq : Continuous q := by fun_prop
    have hq0 : q 0 = upperCoords 0 x.2 := by simp [q, upperCoords]
    have hev : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        q c ∈ (fun y : Total r (1 + 1) l => upperCoords 0 y.2) '' σ.M ∧ c < 1 ∧ 0 < c := by
      refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and
        ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Iio_mem_nhds zero_lt_one)).and self_mem_nhdsWithin)
      exact hq.continuousAt.preimage_mem_nhds
        (by rw [hq0]; exact σ.image_upperCoords_mem_nhds 0 j hx h1 h2)
    obtain ⟨c, ⟨y, hy, hyq⟩, hc1, hc0⟩ := hev.exists
    have hy0 : y.2.1 0 = x.2.1 0 + c * (m - x.2.1 0) := by
      simpa [q, upperCoords] using congrFun (congrArg Prod.fst hyq) ⟨0, le_rfl⟩
    have hy1 : y.2.1 1 = x.2.1 1 := by
      simpa [q, upperCoords] using congrFun (congrArg Prod.fst hyq) ⟨1, Fin.zero_le _⟩
    have hys : y.2.2 = x.2.2 := (congrArg (fun v => v.2) hyq :)
    refine ⟨y, hy, ?_⟩
    have he : y.2 = (fun i : Fin (1 + 1) => if i = 0 then y.2.1 0 else y.2.1 1, y.2.2) :=
      Prod.ext (funext fun i => by fin_cases i <;> simp) rfl
    change y.2 ∈ boxFamily (σ.reindex g).I
    rw [he, hbox, hys, hy1, hy0]
    refine ⟨⟨?_, ?_⟩, hx1⟩
    · have hm : m = ((σ.I 0).a j x.2.2 + (σ.I 0).b j x.2.2) / 2 := rfl
      nlinarith [mul_pos hc0 (sub_pos.2 hlt), mul_nonneg (sub_nonneg.2 hc1.le) (sub_nonneg.2 h1)]
    · have hm : m = ((σ.I 0).a j x.2.2 + (σ.I 0).b j x.2.2) / 2 := rfl
      nlinarith [mul_pos hc0 (sub_pos.2 hlt), mul_nonneg (sub_nonneg.2 hc1.le) (sub_nonneg.2 h2)]
  rcases (σ.reindex g).eq_empty_or_image_upperCoords_eq 0
      (fun y hy => ⟨0, ((σ.reindex g).subset_box y hy 0).1.le,
        ((σ.reindex g).subset_box y hy 0).2.le⟩)
      (fun y _ i' hi' => absurd hi' (Fin.not_lt_zero i')) with h | h
  · rw [h] at hz
    exact hz.elim
  · obtain ⟨y, hy, hyq⟩ := h.superset
      ⟨(fun i : Fin (1 + 1) => if i = 0 then t else u, x.2.2), (hbox t u x.2.2).2 ⟨ht, hu⟩, rfl⟩
    refine ⟨y, hy.1, ?_, ?_, (congrArg (fun v => v.2) hyq :)⟩
    · simpa [upperCoords] using congrFun (congrArg Prod.fst hyq) ⟨0, le_rfl⟩
    · simpa [upperCoords] using congrFun (congrArg Prod.fst hyq) ⟨1, Fin.zero_le _⟩

variable {k : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A 1-morphism whose fibre over the midpoint of its interval in the second direction is a closed
manifold has all its points strictly between its two intervals in the first direction. -/
theorem between_of_isEmbeddedClosedManifold
    (p : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
    {M : Unoriented.BordismB.ClosedManifold k} {j : M.carrier → TotalInf (1 + 1) 0}
    (hj : PBordGamma.IsEmbeddedClosedManifold
        ((((PBordStrGamma.forget (F := F) (E := E) (1 + k) (1 + 1)).app (1 : ℕ)).app _).app
          (op ⦋0⦌) p) M j)
    (y : TotalInf (1 + 1) 0) (hy : y ∈ GraphInf.support F E (p.1.2 0)) :
    (p.1.1 0).b 0 (ExtSimplex.vertex 0) < y.2.1 0 ∧
      y.2.1 0 < (p.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0) := by
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := hr 0
  have hsupp : GraphInf.support F E (p.1.2 0) = Total.toInf '' σ.M := by
    rw [← hG]
    exact σ.image_graphInf
  have hsub : ∀ w ∈ GraphInf.support F E (p.1.2 0), w.2 ∈ boxFamily p.1.1 := by
    intro w hw
    rw [hsupp] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rw [← hI]
    exact σ.subset_box x hx
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∀ s : ExtSimplex 0, s = s₀ :=
    ⟨ExtSimplex.vertex 0, fun s => Subsingleton.elim _ _⟩
  obtain ⟨r', j', hsm, -, -, hjj', hrange⟩ := hj
  have hcont : Continuous fun a => (j a).2.1 0 := by
    have h : (fun a => (j a).2.1 0) = fun a => (j' a).2 0 := funext fun a => by
      rw [hjj' a]
      rfl
    rw [h]
    exact (continuous_apply 0).comp (continuous_snd.comp hsm.continuous)
  have hclosed : IsClosed (Set.range fun a => (j a).2.1 0) :=
    (isCompact_range hcont).isClosed
  -- every height of an interval met by `p` is a height of the fibre
  have key : ∀ i : Fin (((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌) 0).len + 1),
      (p.1.1 0).a i (ExtSimplex.vertex 0) ≤ y.2.1 0 →
      y.2.1 0 ≤ (p.1.1 0).b i (ExtSimplex.vertex 0) →
      Set.Icc ((p.1.1 0).a i (ExtSimplex.vertex 0)) ((p.1.1 0).b i (ExtSimplex.vertex 0)) ⊆
        Set.range fun a => (j a).2.1 0 := by
    intro i hi1 hi2
    rw [hsupp] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxs : x.2.2 = ExtSimplex.vertex 0 := (hs₀ _).trans (hs₀ _).symm
    rw [← closure_Ioo ((p.1.1 0).lt i (ExtSimplex.vertex 0)).ne]
    refine closure_minimal (fun t ht => ?_) hclosed
    have hu := (p.1.1 1).lt 0 (ExtSimplex.vertex 0)
    have e1 : σ.I 0 = p.1.1 0 := congrFun hI 0
    have e2 : σ.I 1 = p.1.1 1 := congrFun hI 1
    obtain ⟨w, hw, hw0, hw1, -⟩ := σ.toPBordSimplex.exists_mem_of_mem_interval rfl i hx
      (by rw [e1, hxs]; exact hi1) (by rw [e1, hxs]; exact hi2) t
      (((p.1.1 1).a 0 (ExtSimplex.vertex 0) + (p.1.1 1).b 0 (ExtSimplex.vertex 0)) / 2)
      (by rw [e1, hxs]; exact ht) (by rw [e2, hxs]; constructor <;> linarith)
    have hmem : Total.toInf w ∈ Set.range j := by
      rw [hrange]
      refine ⟨?_, hw1⟩
      show Total.toInf w ∈ GraphInf.support F E (p.1.2 0)
      rw [hsupp]
      exact ⟨w, hw, rfl⟩
    obtain ⟨a, ha⟩ := hmem
    exact ⟨a, (congrArg (fun v => v.2.1 0) ha).trans hw0⟩
  have hin : ∀ a, j a ∈ GraphInf.support F E (p.1.2 0) := fun a => by
    have h := Set.mem_range_self (f := j) a
    rw [hrange] at h
    exact h.1
  have hb := hsub y hy 0
  have hv : ∀ a, (j a).2.2 = ExtSimplex.vertex 0 := fun a => (hs₀ _).trans (hs₀ _).symm
  have hyv : y.2.2 = ExtSimplex.vertex 0 := (hs₀ _).trans (hs₀ _).symm
  rw [hyv] at hb
  constructor
  · by_contra hle
    obtain ⟨a, ha⟩ := key 0 hb.1.le (not_lt.1 hle)
      (Set.left_mem_Icc.2 ((p.1.1 0).lt 0 _).le)
    have h := (hsub _ (hin a) 0).1
    rw [hv a] at h
    exact h.ne' ha
  · by_contra hle
    obtain ⟨a, ha⟩ := key (Fin.last _) (not_lt.1 hle) hb.2.le
      (Set.right_mem_Icc.2 ((p.1.1 0).lt _ _).le)
    have h := (hsub _ (hin a) 0).2
    rw [hv a] at h
    exact h.ne ha

end HigherBord
