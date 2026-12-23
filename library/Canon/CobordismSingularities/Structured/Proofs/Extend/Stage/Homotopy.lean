import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Mix
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Extensions
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Flatten
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Tuple

/-!
# The homotopy of a stage

Over the data the stage with full spreading and witness runs from the bordism to one with a
further straight wall.  Where that wall is straight already a second homotopy stays among such
bordisms and has the same ends: it grows first the spreading, then the witness and then the
approximation.

## Main definitions

* `CobordismSingularities.Extend.stageHom`: the homotopy.
* `CobordismSingularities.Extend.stageSubHom`: the homotopy among the straighter bordisms.

## Main results

* `CobordismSingularities.Extend.exists_stage`: the stage.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite HigherBord HigherCat Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W W' : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l}

/-- The stage depends on the width only up to equality. -/
theorem IsStage.tuple_width (h : IsStage X i R W τ A C G p) (h' : IsStage X i R W' τ A C G p)
    (e : W' = W) (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) : h'.tuple hk hX = h.tuple hk hX := by
  subst e
  rfl

/-- Along a straight wall the free part is that of the link vector. -/
theorem freePart_wallFun_of_straight (hs : IsStraightBelow X ((i : ℕ) + 1) p)
    {j : Fin ((i : ℕ) + 1)} {β : Fin m} {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i j β) :
    freePart k i (wallFun p i j β q).1 = linkEmb k i q.2.1 ∧
      freePart k i (wallFun p i j β q).2 = linkEmb k i q.2.2 := by
  have hw : wallFun p i j β q = productPoint k i (q.1.1.1, q.1.2.1) q.2 := by
    have hmem : (q, wallFun p i j β q) ∈ X.productWalls p.strata i j β :=
      hs i j β (Nat.lt_succ_self _) ▸ mem_walls_iff.2 ⟨hq, rfl⟩
    obtain ⟨q', -, he⟩ := hmem
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 he
    exact h2.symm
  obtain ⟨hp1, hp2, -, -⟩ := wallFun_proj hq
  have key : ∀ (v s : ℕ → ℝ), (stratumCoords k ((i : ℕ) + 1)).indicator (linkEmb k i v + s) = s →
      freePart k i (linkEmb k i v + s) = linkEmb k i v := fun v s hs' => by
    classical
    funext c
    by_cases hc : c ∈ range (linkCoord k i)
    · obtain ⟨d, rfl⟩ := hc
      have h0 : s (linkCoord k i d) = 0 := by
        rw [← hs']
        exact indicator_of_notMem ((mem_range_linkCoord i.isLt).1 (mem_range_self d)).1 _
      simp [freePart, linkEmb_apply_linkCoord i.isLt.le, linkProj, h0]
    · rw [freePart, linkEmb_eq_zero fun d hd => hc ⟨d, hd⟩,
        linkEmb_eq_zero fun d hd => hc ⟨d, hd⟩]
  rw [hw] at hp1 hp2 ⊢
  exact ⟨key _ _ hp1, key _ _ hp2⟩

/-- An affine function of the time, made a step from zero to one. -/
def phase (a b t : ℝ) : ℝ := Real.smoothTransition (a * t - b)

variable {L : SimplexCategoryᵒᵖ}

/-- The time is smooth. -/
theorem contDiff_stageTime (θ : Δ[1].obj L) : ContDiff ℝ ∞ (stageTime θ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_apply ℝ ℝ 1).comp (ExtSimplex.pushforward _).contDiff)

/-- A phase of the time is smooth. -/
theorem contDiff_phase (a b : ℝ) (θ : Δ[1].obj L) :
    ContDiff ℝ ∞ fun s => phase a b (stageTime θ s) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_stageTime θ).const_smul a).sub contDiff_const)

/-- A phase lies between zero and one. -/
theorem phase_mem (a b t : ℝ) : phase a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- A phase that begins after zero vanishes at zero. -/
theorem phase_eq_zero (a : ℝ) {b t : ℝ} (hb : 0 ≤ b) (ht : t = 0) : phase a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [ht, mul_zero]; linarith)

/-- A phase that ends before one is one at one. -/
theorem phase_eq_one {a b t : ℝ} (hab : b + 1 ≤ a) (ht : t = 1) : phase a b t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [ht, mul_one]; linarith)

/-- The combination where the function vanishes. -/
theorem mixApprox_eq_left {m l : ℕ} {g : (Fin (l + 1) → ℝ) → ℝ}
    {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ} {j : Fin ((i : ℕ) + 1)}
    {β : Fin m} {a : ℕ → ℝ} {b : TotalInf n l} (h : g b.2.2.1 = 0) : mixApprox g G j β a b = a := by
  simp [mixApprox, h]

/-- The combination where the function is one. -/
theorem mixApprox_eq_right {m l : ℕ} {g : (Fin (l + 1) → ℝ) → ℝ}
    {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ} {j : Fin ((i : ℕ) + 1)}
    {β : Fin m} {a : ℕ → ℝ} {b : TotalInf n l} (h : g b.2.2.1 = 1) :
    mixApprox g G j β a b = G j β a b := by
  simp [mixApprox, h]

section SSet

variable {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ}
  {c : ∀ i : Fin k, (X.toStructured.bundle i.succ).Base → ℝ}
  (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n) (hc : ∀ i x, 0 < c i x)
  (hR : ∀ x, c i x ≤ (R x).c / 2)

include hc hR in
/-- The width of a datum is positive and fits the retractions. -/
theorem stageWidth_pos_and_le (d : StageDatum X m K i c R L) :
    0 < stageWidth X c d.1.1.1.1 ∧
      ∀ β, ∀ z ∈ d.1.1.1.1.strata i.succ β, stageWidth X c d.1.1.1.1 ≤ (R z.2.proj).c / 2 := by
  have : ∀ i : Fin k, DiscreteTopology (X.toStructured.bundle i.succ).Base := fun i =>
    inferInstanceAs (DiscreteTopology (WithDiscreteTopology (X.Label i.succ)))
  have h0 := tupleWidth_pos hc d.1.1.1.1
  refine ⟨stageWidth_pos hc _, fun β z hz => ?_⟩
  exact ((div_le_self h0.le (one_le_pow₀ one_le_two)).trans (tupleWidth_le (c := c) _ hz)).trans
    (hR _)

include hc hR in
/-- The stage with full spreading and witness. -/
theorem isStage_full (d : StageDatum X m K i c R L) (θ : Δ[1].obj L) :
    IsStage X i R (stageWidth X c d.1.1.1.1) (stageTime θ) (fun _ => 1) (fun _ => 1) d.1.2
      d.1.1.1.1 where
  pos := (stageWidth_pos_and_le hc hR d).1
  flat := d.1.1.2
  straight := d.1.1.1.2
  width := (stageWidth_pos_and_le hc hR d).2
  approx := d.2
  contDiff := ⟨contDiff_stageTime θ, contDiff_const, contDiff_const⟩
  mem_Icc _ := ⟨stageTime_mem θ _,
    right_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩
  spread_of_witness _ _ := rfl
  still _ h := absurd rfl h

/-- **The homotopy of a stage.** -/
def stageHom : stageData X m K i c R ⊗ Δ[1] ⟶ (straightSub X m K i : SSet.{0}) where
  app _ := TypeCat.ofHom fun x =>
    ⟨(isStage_full hc hR x.1 x.2).tuple hk hX,
      (isStage_full hc hR x.1 x.2).tuple_straightBelow hk hX⟩
  naturality L L' f := by
    ext x : 3
    obtain ⟨d, θ⟩ := x
    refine Subtype.ext ?_
    let φ := f.unop.toOrderHom
    have e : stageWidth X c (d.1.1.1.1.spatial φ) = stageWidth X c d.1.1.1.1 :=
      stageWidth_spatial X c φ _
    have h' := isStage_full hc hR (d.pull f) (Δ[1].map f θ)
    have h'' : IsStage X i R (stageWidth X c d.1.1.1.1) (stageTime (Δ[1].map f θ)) (fun _ => 1)
        (fun _ => 1) (d.pull f).1.2 (d.1.1.1.1.spatial φ) := e ▸ h'
    exact (h''.tuple_width h' e hk hX).trans
      ((isStage_full hc hR d θ).tuple_spatial hk hX h'' (fun s => stageTime_map f θ s)
        (fun _ => rfl) (fun _ => rfl) fun _ _ _ _ => rfl)

/-- The data over the bordisms whose wall of codimension `i + 1` is straight too. -/
abbrev straightData : (stageData X m K i c R).Subcomplex :=
  (nextSub X m K i).preimage (stageProj X m K i c R ≫ (flatSub X m K i c).ι)

include hc hR in
/-- The stage among the straighter bordisms. -/
theorem isStage_sub (d : (straightData (X := X) (m := m) (K := K) (c := c) (R := R) :
    SSet.{0}).obj L) (θ : Δ[1].obj L) :
    IsStage X i R (stageWidth X c d.1.1.1.1.1) (fun _ => 1) (fun s => phase 4 0 (stageTime θ s))
      (fun s => phase 4 1 (stageTime θ s))
      (mixApprox (fun s => phase 2 1 (stageTime θ s)) d.1.1.2) d.1.1.1.1.1 where
  pos := (stageWidth_pos_and_le hc hR d.1).1
  flat := d.1.1.1.2
  straight := d.1.1.1.1.2
  width := (stageWidth_pos_and_le hc hR d.1).2
  approx := d.1.2.mix (contDiff_phase 2 1 θ) (fun _ => phase_mem _ _ _) fun _ _ _ hq =>
    freePart_wallFun_of_straight d.2 hq
  contDiff := ⟨contDiff_const, contDiff_phase 4 0 θ, contDiff_phase 4 1 θ⟩
  mem_Icc _ := ⟨right_mem_Icc.2 zero_le_one, phase_mem _ _ _, phase_mem _ _ _⟩
  spread_of_witness s h := by
    refine Real.smoothTransition.one_of_one_le ?_
    by_contra h'
    exact h (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 h']))
  still s h := by
    refine ⟨fun j β a b hb => ?_, fun _ _ _ hq _ => freePart_wallFun_of_straight d.2 hq⟩
    have hg : phase 2 1 (stageTime θ b.2.2.1) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      by_contra h'
      rw [hb] at h'
      exact h (Real.smoothTransition.one_of_one_le (by linarith [not_le.1 h']))
    simp only [mixApprox, hg, sub_zero, one_smul, zero_smul, add_zero]

/-- **The homotopy among the straighter bordisms.** -/
def stageSubHom : (straightData (X := X) (m := m) (K := K) (c := c) (R := R) : SSet.{0}) ⊗ Δ[1] ⟶
    (nextSub X m K i : SSet.{0}) where
  app _ := TypeCat.ofHom fun x =>
    ⟨⟨(isStage_sub hc hR x.1 x.2).tuple hk hX,
        (isStage_sub hc hR x.1 x.2).tuple_straightBelow hk hX⟩,
      (isStage_sub hc hR x.1 x.2).tuple_straight hk hX fun _ => rfl⟩
  naturality L L' f := by
    ext x : 3
    obtain ⟨d, θ⟩ := x
    refine Subtype.ext (Subtype.ext ?_)
    let φ := f.unop.toOrderHom
    have e : stageWidth X c (d.1.1.1.1.1.spatial φ) = stageWidth X c d.1.1.1.1.1 :=
      stageWidth_spatial X c φ _
    have h' := isStage_sub hc hR
      ((straightData : (stageData X m K i c R).Subcomplex).toSSet.map f d)
      (Δ[1].map f θ)
    have h'' : IsStage X i R (stageWidth X c d.1.1.1.1.1) (fun _ => 1)
        (fun s => phase 4 0 (stageTime (Δ[1].map f θ) s))
        (fun s => phase 4 1 (stageTime (Δ[1].map f θ) s))
        (mixApprox (fun s => phase 2 1 (stageTime (Δ[1].map f θ) s)) (d.1.pull f).1.2)
        (d.1.1.1.1.1.spatial φ) := e ▸ h'
    refine (h''.tuple_width h' e hk hX).trans
      ((isStage_sub hc hR d θ).tuple_spatial hk hX h'' (fun _ => rfl)
        (fun s => by rw [stageTime_map]) (fun s => by rw [stageTime_map]) fun j β a b => ?_)
    exact congrArg (fun t => (1 - phase 2 1 t) • a +
      phase 2 1 t • d.1.1.2 j β a (TotalInf.map φ b)) (stageTime_map f θ b.2.2)

include hX hk hc hR in
/-- **One stage.** Where the data extend from faces, a map homotopic to the identity relative to
the bordisms with one more straight wall that lands in the flat ones gives one that lands among
those. -/
theorem exists_stage (hext : HasExtensions (stageProj X m K i c R))
    {g : (straightSub X m K i : SSet.{0}) ⟶ (straightSub X m K i : SSet.{0})}
    (hg : Test.IsSubHomotopicId (nextSub X m K i) g)
    (hflat : ∀ (L : SimplexCategoryᵒᵖ) x, g.app L x ∈ (flatSub X m K i c).obj L) :
    ∃ g' : (straightSub X m K i : SSet.{0}) ⟶ (straightSub X m K i : SSet.{0}),
      Test.IsSubHomotopicId (nextSub X m K i) g' ∧
        ∀ (L : SimplexCategoryᵒᵖ) x, g'.app L x ∈ (nextSub X m K i).obj L := by
  refine exists_subHomotopicId_stage hg hflat hext (stageHom hX hk hc hR) ?_
    (stageSubHom hX hk hc hR) ?_ ?_ fun L y => ?_
  · ext L y : 4
    exact Subtype.ext ((isStage_full hc hR y _).tuple_eq_self hk hX fun s =>
      Or.inl (stageTime_ι₀ y s))
  · ext L d : 4
    refine Subtype.ext ((isStage_sub hc hR d _).tuple_eq_self hk hX fun s =>
      Or.inr ⟨?_, ?_, fun j β a b hb => ?_, fun _ _ _ hq _ =>
        freePart_wallFun_of_straight d.2 hq⟩)
    · exact phase_eq_zero _ (le_refl 0) (stageTime_ι₀ d s)
    · exact phase_eq_zero _ zero_le_one (stageTime_ι₀ d s)
    · exact mixApprox_eq_left (phase_eq_zero _ zero_le_one (stageTime_ι₀ d b.2.2))
  · ext L d : 4
    refine Subtype.ext ((isStage_full hc hR d.1 _).tuple_congr hk hX (isStage_sub hc hR d _)
      (fun s => (stageTime_ι₁ d.1 s).symm) (fun s => ?_) (fun s => ?_) fun j β a b => ?_)
    · exact phase_eq_one (by norm_num) (stageTime_ι₁ d s)
    · exact phase_eq_one (by norm_num) (stageTime_ι₁ d s)
    · exact mixApprox_eq_right (phase_eq_one (by norm_num) (stageTime_ι₁ d b.2.2))
  · exact (isStage_full hc hR y _).tuple_straight hk hX fun s => stageTime_ι₁ y s

end SSet

end CobordismSingularities.Extend
