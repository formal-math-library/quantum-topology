/-
The circle of a copy of a cap lies in the normal closure of the circles round what is cut out.
-/
import Canon.Lemmas.DiscEmbedding.Good.HoledDisc
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.Loops

/-!
# The circles of the copies of caps

A copy of a cap is a disc less the holes of its moves, or at the last depth less its small
punctures, so its circle has at least the weight of the circles round these.

## Main results

* `DiscEmbedding.CopyRoutes.loopWeight_capRim_of_lt`: copies of less depth, by their holes.
* `DiscEmbedding.CopyRoutes.loopWeight_capRim_of_eq`: copies of the last depth have weight one.
-/

open Set Complex Topology

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}
  {P : PlumbingList A}

namespace CopyRoutes

variable (R : CopyRoutes P) (k : ℕ) [Finite A.ι] [∀ c, Finite (A.J c)]
  [ContinuousConstSMul G E]

/-- A copy of a cap that keeps a disc less finitely many squares has the weight of their
circles. -/
theorem loopWeight_capRim_of_squares {i : (R.layout k).CapCopy}
    {γ : C(Circle, (R.layout k).support)} (hγ : R.IsCapRim k i γ) {ι : Type*} [Finite ι]
    (c : ι → ℂ) (r : ι → ℝ) (hr : ∀ j, 0 < r j)
    (hin : ∀ j x, squareNorm (x - c j) ≤ r j → ‖x‖ < 1 - (R.layout k).capVal i)
    (hdisj : Pairwise fun j l => ∀ x, squareNorm (x - c j) ≤ r j → r l < squareNorm (x - c l))
    (hsub : ∀ x, ‖x‖ ≤ 1 - (R.layout k).capVal i → (∀ j, r j ≤ squareNorm (x - c j)) →
      x ∈ (R.layout k).sheetDomain i)
    {S : Set C(Circle, (R.layout k).support)} {w : ℕ}
    (hholes : ∀ j, ∀ γ₀ : C(Circle, (R.layout k).support),
      (∀ z, (γ₀ z : E) = (R.layout k).capPos i • A.φ₂ ((R.layout k).cap i)
        (c j + squareCircle (r j) z, diagPoint ((R.layout k).capVal i))) → LoopWeight S w γ₀) :
    LoopWeight S w γ := by
  classical
  have ha := (R.isValid_layout k).capVal_mem i
  have hR : 0 < 1 - (R.layout k).capVal i := by linarith [ha.2, A.δ_pos.2]
  set D : Set ℂ := {x | ‖x‖ ≤ 1 - (R.layout k).capVal i ∧ ∀ j, r j ≤ squareNorm (x - c j)}
  set f : ℂ → (R.layout k).support := fun x => if hx : x ∈ (R.layout k).sheetDomain i then
    ⟨_, R.capPoint_mem k i hx⟩ else γ 1 with hfdef
  have hf : ∀ {x}, x ∈ (R.layout k).sheetDomain i → (f x : E) = (R.layout k).capPos i •
      A.φ₂ ((R.layout k).cap i) (x, diagPoint ((R.layout k).capVal i)) := fun {x} hx => by
    simp only [hfdef]
    rw [dif_pos hx]
  have hfc : ContinuousOn f D := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact ((((A.continuous_φ₂ _).comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
      ⟨hx.1.trans (by linarith [ha.1]), by
        rw [squareNorm_diagPoint ha.1.le]; exact ha.2⟩)).const_smul _).congr
      fun x hx => hf (hsub x hx.1 hx.2)
  have hhole : ∀ (j : ι) (z : Circle), c j + squareCircle (r j) z ∈ D := fun j z => by
    have hz := squareNorm_squareCircle (hr j).le z
    refine ⟨(hin j _ (by rw [add_sub_cancel_left, hz])).le, fun l => ?_⟩
    rcases eq_or_ne j l with rfl | hne
    · rw [add_sub_cancel_left, hz]
    · exact (hdisj hne _ (by rw [add_sub_cancel_left, hz])).le
  let hole : ι → C(Circle, (R.layout k).support) := fun j =>
    ⟨fun z => f (c j + squareCircle (r j) z),
      hfc.comp_continuous (continuous_const.add (squareCircle (r j)).continuous) (hhole j)⟩
  have hbd : ∀ z : Circle, γ z = f (((1 - (R.layout k).capVal i : ℝ) : ℂ) * z) := fun z => by
    obtain ⟨y, -, rfl⟩ := exists_angle z
    refine Subtype.ext ?_
    rw [hγ y, ← collarPoint_eq_mul, hf (R.collarPoint_mem_sheetDomain k i y)]
  intro g hg
  have hmem := mem_normalClosure_of_holedDisc hR hr hin hdisj hfc hbd hole (fun _ _ => rfl) hg
  have := normal_weightSubgroup (loopElements S (γ 1)) w
  refine Subgroup.normalClosure_le_normal ?_ hmem
  rintro h ⟨j, hj⟩
  exact (hholes j (hole j) fun z => hf (hsub _ (hhole j z).1 (hhole j z).2)).mem_weightSubgroup hj

/-- **A copy of less depth has the weight of the boundaries of its holes.** -/
theorem loopWeight_capRim_of_lt {i : (R.layout k).CapCopy} (hd : i.1.depth < k)
    {γ : C(Circle, (R.layout k).support)} (hγ : R.IsCapRim k i γ)
    {S : Set C(Circle, (R.layout k).support)} {c : ℕ}
    (hholes : ∀ m, (R.layout k).src m = i → ∀ γ₀ : C(Circle, (R.layout k).support),
      (∀ z, (γ₀ z : E) = (R.layout k).capPos i • A.φ₂ ((R.layout k).cap i)
        (((R.layout k).site m).2.1 + squareCircle ((R.layout k).r m) z,
          diagPoint ((R.layout k).capVal i))) → LoopWeight S c γ₀) :
    LoopWeight S c γ := by
  have hL := R.isValid_layout k
  have hr : ∀ m, 0 < (R.layout k).r m ∧ (R.layout k).r m < A.δ := fun m => by
    obtain ⟨h0, h1, h2, h3, -⟩ := hL.move_mem m
    exact ⟨h0, by linarith⟩
  have : Finite (R.layout k).Move := inferInstanceAs (Finite (MoveIndex P k))
  refine R.loopWeight_capRim_of_squares k hγ (ι := {m // (R.layout k).src m = i})
    (fun m => ((R.layout k).site m.1).2.1) (fun m => (R.layout k).r m.1) (fun m => (hr m.1).1)
    (fun m x hx => ?_) (fun m m' hne x hx => ?_) (fun x hx hsq => ?_) (fun m => hholes m.1 m.2)
  · have h1 : ‖((R.layout k).site m.1).2.1‖ + 2 * A.δ < 1 - A.δ :=
      A.pairs_norm _ _ _ _ _ _ (hL.site_mem m.1).1
    change squareNorm (x - ((R.layout k).site m.1).2.1) ≤ (R.layout k).r m.1 at hx
    have h2 := norm_le_two_mul_squareNorm (x - ((R.layout k).site m.1).2.1)
    have h3 := norm_le_norm_add_norm_sub' x ((R.layout k).site m.1).2.1
    linarith [(hr m.1).2, (hL.capVal_mem i).2]
  · have he : m.1.1.1 = m'.1.1.1 :=
      (congrArg Subtype.val m.2).trans (congrArg Subtype.val m'.2).symm
    have hsep := R.sep m.1.1.2 m'.1.1.2 (m.1.2.2.2.1.trans (by rw [he]; exact m'.1.2.2.2.1.symm))
      fun h => hne (Subtype.ext (Subtype.ext (Prod.ext he h)))
    have h1 := squareNorm_sub_le ((R.layout k).site m.1).2.1 x ((R.layout k).site m'.1).2.1
    rw [squareNorm_sub_comm ((R.layout k).site m.1).2.1 x] at h1
    change squareNorm (x - ((R.layout k).site m.1).2.1) ≤ _ at hx
    change _ ≤ squareNorm (((R.layout k).site m.1).2.1 - ((R.layout k).site m'.1).2.1) at hsep
    linarith [(hr m.1).2, (hr m'.1).2]
  · exact ⟨by linarith, fun m hm => hsq ⟨m, hm⟩, fun s j hs => absurd hs.1 hd.ne⟩

/-- **A copy of the last depth has weight one in the circles round small punctures.** -/
theorem loopWeight_capRim_of_eq {i : (R.layout k).CapCopy} (hd : i.1.depth = k)
    {γ : C(Circle, (R.layout k).support)} (hγ : R.IsCapRim k i γ) :
    LoopWeight (⋃ g, R.smallLoops k g) 1 γ := by
  have hε := (R.isValid_layout k).ε_pos
  have hfin : {x : ℂ | ∃ s j, (R.layout k).Small i s j ∧ R.smallCentre k s j = x}.Finite := by
    refine (finite_range fun u : Fin P.n × CapIndex P k =>
      R.smallCentre k (P.site u.1) u.2).subset ?_
    rintro x ⟨s, j, hs, rfl⟩
    obtain ⟨-, e, rfl, -⟩ := hs
    exact ⟨(e, j), rfl⟩
  have := hfin.to_subtype
  refine R.loopWeight_capRim_of_squares k hγ
    (ι := {x : ℂ | ∃ s j, (R.layout k).Small i s j ∧ R.smallCentre k s j = x})
    (fun x => x.1) (fun _ => (R.layout k).ε) (fun _ => hε) ?_ ?_ ?_ ?_
  · rintro ⟨-, s, j, hs, rfl⟩ x hx
    have h2 := norm_le_two_mul_squareNorm (x - R.smallCentre k s j)
    have h3 := norm_le_norm_add_norm_sub' x (R.smallCentre k s j)
    linarith [R.norm_smallCentre_add_le k hs]
  · rintro ⟨-, s, j, hs, rfl⟩ ⟨-, s', j', hs', rfl⟩ hne x hx
    rcases R.smallCentre_eq_or_le k hs hs' with h | h
    · exact absurd (Subtype.ext h) hne
    have h1 := squareNorm_sub_le (R.smallCentre k s j) x (R.smallCentre k s' j')
    rw [squareNorm_sub_comm (R.smallCentre k s j) x] at h1
    change squareNorm (x - R.smallCentre k s j) ≤ _ at hx
    linarith
  · intro x hx hsq
    refine ⟨by linarith, fun m hm => ?_, fun s j hs => ?_⟩
    · have h1 : m.1.1 = i.1 := congrArg Subtype.val hm
      have h2 := m.2.2.1
      rw [h1, hd] at h2
      exact absurd h2 (lt_irrefl k)
    · rw [sub_sub]
      exact hsq ⟨_, s, j, hs, rfl⟩
  · rintro ⟨-, s, j, hs, rfl⟩ γ₀ hγ₀
    exact LoopWeight.of_mem_set (mem_iUnion.2 ⟨_, i, s, j, hs, rfl, hγ₀⟩)

end CopyRoutes

end DiscEmbedding
