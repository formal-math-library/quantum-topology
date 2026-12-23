import Canon.Lemmas.CobordismSingularities.ConeNeighbourhood

/-!
# The cone on a link is a neighbourhood of its vertex

The cone on a link satisfies the conditions on a neighbourhood of a singular point.

## Main results

* `CobordismSingularities.SingularityDatum.isConeNeighbourhood_cone`: the statement.
-/

open CategoryTheory Simplicial Opposite Bundle Function HigherBord HigherCat

noncomputable section

namespace CobordismSingularities

variable {n k : ℕ}

/-- Over an interval in the direction `i` a family of bordisms has vertical vectors with any
components in the directions from `i` on. -/
theorem exists_mem_verticalSpace_of_mem_interval {r d l N : ℕ} {K : Fin d → ℕ}
    (σ : PBordSimplex r N d K l) {i : Fin d} {a : Fin (K i + 1)} {x : Total r d l} (hx : x ∈ σ.M)
    (h₁ : (σ.I i).a a x.2.2 ≤ x.2.1 i) (h₂ : x.2.1 i ≤ (σ.I i).b a x.2.2) (w : Fin d → ℝ) :
    ∃ v ∈ verticalSpace σ.M x, ∀ i' ≥ i, v.2 i' = w i' := by
  obtain ⟨-, c, F, -, hF, -, hT⟩ := σ.cut_submersive i a x hx h₁ h₂
  obtain ⟨e, he, hp⟩ := hT (fun i' => w i', 0) ⟨trivial, Submodule.zero_mem _⟩
  have h₀ : e.2.2 = 0 := congrArg Prod.snd hp
  refine ⟨(e.1, e.2.1), ?_, fun i' hi' => congrFun (congrArg Prod.fst hp) ⟨i', hi'⟩⟩
  change ((e.1, e.2.1, 0) : Ambient r d l) ∈ tangentSpace (Total.toAmbient '' σ.M) x.toAmbient
  rw [tangentSpace_eq_ker hF ⟨x, hx, rfl⟩, ← h₀]
  exact he

/-- Over an interval in the direction `d` a stratum has vectors with any components in the
directions from `d` on. -/
theorem IsStratum.exists_vector_over {j c l m : ℕ} {L : Type} {K : Fin n → ℕ}
    {I : ∀ d : Fin n, IntSimplex (K d) l} {G : Fin m → Set (StratumGraph n j L l)}
    (h : IsStratum c I G) {β : Fin m} {z : StratumGraph n j L l} (hz : z ∈ G β) {d : Fin n}
    {a : Fin (K d + 1)} (h₁ : (I d).a a z.1.1.2.2 ≤ z.1.1.2.1 d)
    (h₂ : z.1.1.2.1 d ≤ (I d).b a z.1.1.2.2) (w : Fin n → ℝ) :
    ∃ z' ∈ G β, z'.1.1 = z.1.1 ∧ ∀ d' ≥ d, z'.1.2.2 d' = w d' := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨rfl, -, F, -, -, hG⟩ := hσ β
  rw [hG] at hz ⊢
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨v, hv, hw⟩ := exists_mem_verticalSpace_of_mem_interval (σ β) q.2.1.1 h₁ h₂ w
  exact ⟨_, ⟨⟨(q.1.1, v), ⟨q.2.1.1, hv⟩, q.2.2⟩, rfl⟩, rfl, hw⟩

/-- Where the rise of a cone is small its speed is less than one. -/
theorem exists_deriv_coneRise_lt_one : ∃ δ > 0, ∀ s, 0 ≤ s → coneRise s < δ →
    0 ≤ deriv coneRise s ∧ deriv coneRise s < 1 := by
  have hc : Continuous (deriv coneRise) := contDiff_coneRise.continuous_deriv (by simp)
  have h₁ : deriv coneRise 1 = 0 := by
    have h : Set.Ioo (-1 : ℝ) 1 ⊆ deriv coneRise ⁻¹' {0} := fun s hs =>
      deriv_coneRise_eq_zero (abs_lt.2 hs)
    have h' := closure_minimal h (isClosed_singleton.preimage hc)
    rw [closure_Ioo (by norm_num)] at h'
    exact h' (by norm_num)
  have hmono : StrictMonoOn coneRise (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1) contDiff_coneRise.continuous.continuousOn fun s hs =>
      deriv_coneRise_pos (by rwa [interior_Ici] at hs)
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 1)) 1 one_pos
  have h₀ : coneRise 1 = 0 := coneRise_eq_zero (by norm_num)
  refine ⟨coneRise (1 + η / 2), h₀ ▸ hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith))
    (by linarith), fun s hs hlt => ?_⟩
  rcases lt_or_ge s 1 with h₂ | h₂
  · rw [deriv_coneRise_eq_zero (abs_lt.2 ⟨by linarith, h₂⟩)]
    exact ⟨le_rfl, one_pos⟩
  · have h₃ : s < 1 + η / 2 := (hmono.lt_iff_lt h₂ (Set.mem_Ici.2 (by linarith))).1 hlt
    have h₄ := h (x := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [h₁, Real.dist_eq, sub_zero] at h₄
    refine ⟨?_, (abs_lt.1 h₄).2⟩
    rcases h₂.lt_or_eq with h₅ | rfl
    · exact (deriv_coneRise_pos h₅).le
    · exact h₁.ge

namespace SingularityDatum

variable (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- A link is a product with cones where a radial coordinate is less than a constant. -/
theorem exists_cones_link (i : Fin k) (j : Fin ((i : ℕ) + 1)) : ∃ ε > 0,
    ∀ z : X.below.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0,
      z.1.1.1 (radialCoord k i) < ε →
        (z ∈ linkGraph k k '' X.link (Fin.last k) x (j.castLE (Nat.succ_le_succ i.isLt.le)) ↔
          z ∈ X.below.toShape.coneGraph i j (linkGraph k k '' X.link (Fin.last k) x i.succ)) := by
  obtain ⟨ε, -, hpos, hε⟩ := (X.isTuple_linkObject x).2.2 i j 0
  let t : Fin n → ℝ := Function.update (fun _ => 1 / 2) X.coneDirection (7 / 8)
  have ht : ∀ s : ExtSimplex 0, ((t, s) : (Fin n → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals n k) := fun s => X.update_mem_box (q := (fun _ => 1 / 2, s))
    fun d => by
      dsimp only
      rw [(coneIntervals_span d _).1, (coneIntervals_span d _).2]
      norm_num
  have hhalf : ∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2 := fun d hd =>
    Function.update_of_ne (fun h => hd.ne (congrArg Fin.val h)) _ _
  let s₀ : ExtSimplex 0 := ⟨fun _ => 1, by simp⟩
  -- every triple of the link may be taken at other times
  have hmove : ∀ (j' : Fin (k + 1)) (z : X.below.toShape.Graph j' 0)
      (_ : z ∈ linkGraph k k '' X.link (Fin.last k) x j') (t' : Fin n → ℝ),
      (∀ d : Fin n, (d : ℕ) < k → t' d = 1 / 2) → ((t', z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex 0) ∈
        boxFamily (linkIntervals n k) → ((((z.1.1.1, (t', z.1.1.2.2)), z.1.2), z.2) :
          X.below.toShape.Graph j' 0) ∈ linkGraph k k '' X.link (Fin.last k) x j' :=
    fun j' z hz t' h h' => (X.linkObject_cylinder x j' hz).2 t'
      (fun d hd => (h d hd).trans ((X.linkObject_cylinder x j' hz).1 d hd).1.symm) h'
  have hcone : ∀ (z : X.below.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0)
      (_ : z ∈ X.below.toShape.coneGraph i j (linkGraph k k '' X.link (Fin.last k) x i.succ))
      (t' : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) < k → t' d = 1 / 2) →
      ((t', z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals n k) →
        ((((z.1.1.1, (t', z.1.1.2.2)), z.1.2), z.2) :
          X.below.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0) ∈
            X.below.toShape.coneGraph i j (linkGraph k k '' X.link (Fin.last k) x i.succ) := by
    rintro z ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩ t' h h'
    have hs : z.1.1.2.2 = zS.1.1.2.2 := Subsingleton.elim _ _
    have hx : z.1.1.1 = Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + zS.1.1.1 :=
      congrArg (fun w : TotalInf n 0 => w.1) h1
    exact ⟨_, hmove i.succ zS hS t' h (hs ▸ h'), zE, hE, a, b, ha, Prod.ext hx (Prod.ext rfl hs),
      h2, h3, h4⟩
  have hL : ∀ (j' : Fin (k + 1)) (z : X.below.toShape.Graph j' 0)
      (_ : z ∈ linkGraph k k '' X.link (Fin.last k) x j'),
      (∀ d : Fin n, (d : ℕ) < k → z.1.1.2.1 d = 1 / 2) ∧ z.1.1.2 ∈ boxFamily (linkIntervals n k) :=
    fun j' z hz => ⟨fun d hd => ((X.linkObject_cylinder x j' hz).1 d hd).1,
      ((X.isTuple_linkObject x).1 j').subset_box 0 hz⟩
  refine ⟨ε (t, s₀), hpos _ (ht s₀), fun z hz => ?_⟩
  have key := hε ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2))
    (by rwa [Subsingleton.elim z.1.1.2.2 s₀])
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := hL _ z h
    exact hcone _ (key.1 (hmove _ z h t hhalf (ht _))) z.1.1.2.1 h₁ h₂
  · intro h
    obtain ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩ := id h
    have h₀ : z.1.1.2 = zS.1.1.2 := (congrArg (fun w : TotalInf n 0 => w.2) h1 :)
    obtain ⟨h₁, h₂⟩ := hL _ zS hS
    rw [← h₀] at h₁ h₂
    exact hmove _ _ (key.2 (hcone z h t hhalf (ht _))) z.1.1.2.1 h₁ h₂

/-- The strata of a link have vectors with any components in the direction of the cone and the later
ones. -/
theorem exists_vector_link (j : Fin (k + 1)) {y : X.below.toShape.Graph j 0}
    (hy : y ∈ linkGraph k k '' X.link (Fin.last k) x j) (w : Fin n → ℝ) :
    ∃ y' ∈ linkGraph k k '' X.link (Fin.last k) x j,
      y'.1.1 = y.1.1 ∧ ∀ d ≥ X.coneDirection, y'.1.2.2 d = w d := by
  have h := (X.isTuple_linkObject x).1 j
  have hbox := h.subset_box 0 hy X.coneDirection
  have h₀ := X.linkIntervals_coneDirection 0 y.1.1.2.2
  have h₁ := X.linkIntervals_coneDirection (Fin.last _) y.1.1.2.2
  refine h.exists_vector_over (β := 0) hy (d := X.coneDirection) (a := 0) ?_ ?_ w
  · exact hbox.1.le
  · rw [h₀.2, ← h₁.2]
    exact hbox.2.le

/-- The triples of the cone on a link are those of its vertex and those of the link moved along the
curve of a cone. -/
theorem forall_mem_coneGraphs {P : ∀ j : Fin (k + 2), X.toShape.Graph j 0 → Prop}
    (hlast : ∀ z ∈ vertexGraph X.length_le (coneIntervals n k) x, P (Fin.last (k + 1)) z)
    (hcast : ∀ (j : Fin (k + 1)), ∀ s ∈ Set.Ico (0 : ℝ) (3 / 2),
      ∀ y ∈ linkGraph k k '' X.link (Fin.last k) x j, P j.castSucc (bendPoint X.coneDirection s y))
    (j : Fin (k + 2)) (β : Fin 1) (z : X.toShape.Graph j 0) (hz : z ∈ X.coneGraphs x j β) :
    P j z := by
  induction j using Fin.lastCases with
  | last => exact hlast z (X.coneGraphs_last x β ▸ hz)
  | cast j =>
    rw [X.coneGraphs_castSucc] at hz
    obtain ⟨s, hs, y, hy, rfl⟩ := hz
    exact hcast j s hs y hy

/-- The cone on a link has vectors with any component along its curve and any later components. -/
theorem exists_vector_bendPoint (j : Fin (k + 1)) (β : Fin 1) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) (3 / 2)) {y : X.below.toShape.Graph j 0}
    (hy : y ∈ linkGraph k k '' X.link (Fin.last k) x j) (b : ℝ) (w : Fin n → ℝ) :
    ∃ z' ∈ X.coneGraphs x j.castSucc β, z'.1.1 = (bendPoint X.coneDirection s y).1.1 ∧
        z'.1.2.1 (radialCoord (k + 1) (Fin.last k)) = (1 - deriv coneRise s) * b ∧
          z'.1.2.2 X.coneDirection = deriv coneRise s * b ∧
            ∀ d > X.coneDirection, z'.1.2.2 d = w d := by
  obtain ⟨y', hy', hyy, hw⟩ := X.exists_vector_link x j hy (Function.update w X.coneDirection b)
  have hb : y'.1.2.2 X.coneDirection = b := (hw _ le_rfl).trans (Function.update_self _ _ _)
  refine ⟨bendPoint X.coneDirection s y', ?_, ?_, ?_, ?_, fun d hd => ?_⟩
  · rw [X.coneGraphs_castSucc]
    exact ⟨s, hs, y', hy', rfl⟩
  · change (shiftInf (coneRadial s) y'.1.1.1,
      (Function.update y'.1.1.2.1 X.coneDirection (1 / 2 + coneRise s), y'.1.1.2.2)) = _
    rw [hyy]
    rfl
  · rw [show radialCoord (k + 1) (Fin.last k) = 0 from Nat.sub_self (k + 1), ← hb]
    rfl
  · rw [← hb]
    exact Function.update_self _ _ _
  · exact (Function.update_of_ne hd.ne' _ _).trans
      ((hw d hd.le).trans (Function.update_of_ne hd.ne' _ _))

/-- **The cone on a link is a neighbourhood of its vertex.** -/
theorem isConeNeighbourhood_cone : X.IsConeNeighbourhood x (X.cone x) where
  span s := coneIntervals_span _ s
  outer a s := (coneIntervals_outer le_rfl a s).imp (fun h => h.trans_lt (by norm_num))
    fun h => lt_of_lt_of_le (by norm_num) h
  top j hj := absurd hj (Fin.le_last j).not_gt
  cones a j := by
    induction a using Fin.lastCases with
    | last =>
      refine ⟨1, one_pos, fun β z hz => ?_⟩
      change z ∈ X.coneGraphs x j.castSucc β ↔
        z ∈ X.toShape.coneGraph (Fin.last k) j (X.coneGraphs x (Fin.last (k + 1)) β)
      rw [X.coneGraphs_castSucc, X.coneGraphs_last]
      exact X.mem_bendGraph_iff_top x j hz
    | cast i =>
      obtain ⟨ε, hε, h⟩ := X.exists_cones_link x i j
      refine ⟨ε, hε, fun β z hz => ?_⟩
      change z ∈ X.coneGraphs x (j.castLE (Nat.succ_le_succ i.isLt.le)).castSucc β ↔
        z ∈ X.toShape.coneGraph i.castSucc j (X.coneGraphs x i.succ.castSucc β)
      rw [X.coneGraphs_castSucc, X.coneGraphs_castSucc]
      exact X.mem_bendGraph_iff_coneGraph x i j (ε := fun _ => ε) h hz
  lower d hd a j β z hz := by
    have h : z.1.1.2.1 d = 1 / 2 := by
      refine X.forall_mem_coneGraphs x (P := fun _ z => z.1.1.2.1 d = 1 / 2) (fun z hz => ?_)
        (fun j s _ y hy => ?_) j β z hz
      · exact hz.2.2.1 d (Nat.lt_succ_of_lt hd)
      · exact (Function.update_of_ne hd.ne _ _).trans ((X.linkObject_cylinder x j hy).1 d hd).1
    rw [h]
    exact (coneIntervals_outer (le_of_lt hd) a _).symm.imp
      (fun h => lt_of_lt_of_le (by norm_num) h) fun h => h.trans_lt (by norm_num)
  half_le j β z hz := by
    refine X.forall_mem_coneGraphs x (P := fun _ z => 1 / 2 ≤ z.1.1.2.1 X.coneDirection)
      (fun z hz => ?_) (fun j s hs y hy => ?_) j β z hz
    · exact (hz.2.2.1 _ (Nat.lt_succ_self k)).ge
    · change 1 / 2 ≤ Function.update y.1.1.2.1 X.coneDirection (1 / 2 + coneRise s) X.coneDirection
      rw [Function.update_self]
      linarith [coneRise_nonneg hs.1]
  near := by
    obtain ⟨δ, hδ, h⟩ := exists_deriv_coneRise_lt_one
    refine ⟨δ, hδ, fun j β z hz => X.forall_mem_coneGraphs x (P := fun j z =>
      z.1.1.2.1 X.coneDirection < 1 / 2 + δ → 1 / 2 < z.1.1.1 (radialCoord (k + 1) (Fin.last k)) →
        ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (r : ℝ) (w : Fin n → ℝ), ∃ z' ∈ X.coneGraphs x j β, z'.1.1 = z.1.1 ∧
          z'.1.2.1 (radialCoord (k + 1) (Fin.last k)) = r ∧ z'.1.2.2 X.coneDirection = τ * r ∧
            ∀ d > X.coneDirection, z'.1.2.2 d = w d) (fun z hz _ h => ?_)
      (fun j s hs y hy hlt _ => ?_) j β z hz⟩
    · rw [hz.1] at h
      exact absurd h (by norm_num)
    · have ht : (bendPoint X.coneDirection s y).1.1.2.1 X.coneDirection = 1 / 2 + coneRise s :=
        Function.update_self _ _ _
      rw [ht] at hlt
      obtain ⟨h₀, h₁⟩ := h s hs.1 (by linarith)
      refine ⟨deriv coneRise s / (1 - deriv coneRise s), div_nonneg h₀ (by linarith), fun r w => ?_⟩
      obtain ⟨z', hz', h₂, h₃, h₄, h₅⟩ := X.exists_vector_bendPoint x j β hs hy
        (r / (1 - deriv coneRise s)) w
      have h₆ : 1 - deriv coneRise s ≠ 0 := by linarith
      exact ⟨z', hz', h₂, h₃.trans (by field_simp), h₄.trans (by field_simp), h₅⟩
  regular j β z hz h w := by
    refine X.forall_mem_coneGraphs x (P := fun j z => 1 / 2 < z.1.1.2.1 X.coneDirection →
      ∃ z' ∈ X.coneGraphs x j β, z'.1.1 = z.1.1 ∧ ∀ d ≥ X.coneDirection, z'.1.2.2 d = w d)
      (fun z hz h => ?_) (fun j s hs y hy h => ?_) j β z hz h
    · exact absurd (hz.2.2.1 _ (Nat.lt_succ_self k)) h.ne'
    · have ht : (bendPoint X.coneDirection s y).1.1.2.1 X.coneDirection = 1 / 2 + coneRise s :=
        Function.update_self _ _ _
      rw [ht] at h
      have h₀ : deriv coneRise s ≠ 0 :=
        (deriv_coneRise_pos_of_ne_zero (s := s) (by linarith)).ne'
      obtain ⟨z', hz', h₁, -, h₃, h₄⟩ := X.exists_vector_bendPoint x j β hs hy
        (w X.coneDirection / deriv coneRise s) w
      refine ⟨z', hz', h₁, fun d hd => ?_⟩
      rcases hd.lt_or_eq with h₅ | rfl
      · exact h₄ d h₅
      · exact h₃.trans (mul_div_cancel₀ _ h₀)
  intervals := rfl
  vertex := rfl
  flat := ⟨1, one_pos, fun j z _ hz => by
    change z ∈ X.coneGraphs x j.castSucc 0 ↔ _
    rw [X.coneGraphs_castSucc, X.coneGraphs_last]
    exact X.mem_bendGraph_iff_top x j (by rwa [radialCoord, Nat.sub_self])⟩

end SingularityDatum

end CobordismSingularities
