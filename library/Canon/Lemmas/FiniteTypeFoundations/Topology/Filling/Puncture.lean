/-
Reglued regions off the tubes of a presentation give surgeries of what is presented.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents
import Canon.Lemmas.FiniteTypeFoundations.Topology.FactorOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Exchange
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryExists
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior
import Canon.Lemmas.TopManifold.EuclideanOrientationPair

/-!
# Surgery inside a presentation

Let tubes in the cube fill a tangle which presents a cobordism.  The part of the open cube off
the tubes is an open part of the interior of the cobordism, and where it reaches the side of the
cube it has the orientation of the cobordism.  A regluing of the cube along solid
tori in this part, which fixes the boundary and carries the tubes to other tubes, turns the
cobordism into one presented by the tangle which these other tubes fill.  This is how surgery on
a clasper moves the strands of a presentation.

## Main results

* `FiniteTypeFoundations.IsOpenSolidTori.isCompact_tubeCores`.
* `FiniteTypeFoundations.IsTopologicalRegluing.image_compl_tubeCores`.
* `FiniteTypeFoundations.IsFilledBy.exists_surgery_of_regluing`: the surgery and the orientation.
-/

open Set Metric Topology TopManifold
open Clasper.GraphClasper (tubeCores)

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree

section Regluing

variable {ι M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {κ : ι → ℝ × ℂ → M}
  {φ : M → M'} {ν : ι → ℝ × ℂ → M'}

/-- A point of a punctured disc as a product of its modulus and a point of the circle. -/
theorem exists_polar {q : ℝ × ℂ} (h0 : q.2 ≠ 0) (h1 : ‖q.2‖ < 1) :
    ∃ t θ r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ q = (-θ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
  ⟨q.2.arg, -q.1, ‖q.2‖, ⟨norm_pos_iff.2 h0, h1⟩,
    Prod.ext (neg_neg q.1).symm (Complex.norm_mul_exp_arg_mul_I q.2).symm⟩

/-- A point of a solid torus off its core is off all cores. -/
theorem IsOpenSolidTori.notMem_tubeCores (hκ : IsOpenSolidTori κ) (x : ι) {q : ℝ × ℂ}
    (h0 : q.2 ≠ 0) (h1 : ‖q.2‖ < 1) : κ x q ∉ tubeCores κ := fun hm => by
  obtain ⟨x', s, e⟩ := by simpa [tubeCores] using hm
  exact h0 ((hκ.2 x' x (s, 0) ⟨trivial, mem_ball_self one_pos⟩ q
    ⟨trivial, mem_ball_zero_iff.2 h1⟩).1 e).2.1.symm

/-- The cores of finitely many solid tori form a compact set. -/
theorem IsOpenSolidTori.isCompact_tubeCores [Finite ι] (hκ : IsOpenSolidTori κ) :
    IsCompact (tubeCores κ) := by
  unfold tubeCores
  refine isCompact_iUnion fun x => ?_
  have h0 : ∀ t : ℝ, ((t, 0) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 := fun t =>
    ⟨trivial, mem_ball_self one_pos⟩
  have hper : Function.Periodic (fun t : ℝ => κ x (t, 0)) (2 * Real.pi) := fun t =>
    (hκ.2 x x _ (h0 _) _ (h0 _)).2 ⟨rfl, rfl, by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]⟩
  rw [← hper.image_Icc Real.two_pi_pos 0]
  exact isCompact_Icc.image_of_continuousOn
    ((hκ.1 x).1.comp (by fun_prop) fun t _ => h0 t)

/-- A regluing maps the complement of the cores onto the complement of the new cores. -/
theorem IsTopologicalRegluing.image_compl_tubeCores (hκ : IsOpenSolidTori κ)
    (h : IsTopologicalRegluing κ φ ν) : φ '' (tubeCores κ)ᶜ = (tubeCores ν)ᶜ := by
  obtain ⟨-, -, hout, hall, hglue⟩ := h
  refine Subset.antisymm (fun y hy hm => ?_) fun y hy => ?_
  · obtain ⟨x, s, rfl⟩ := by simpa [tubeCores] using hm
    exact hout x s hy
  · rcases hall.ge (mem_univ y) with hy' | hy'
    · exact hy'
    obtain ⟨x, q, ⟨-, hq⟩, rfl⟩ := mem_iUnion.1 hy'
    rw [mem_ball_zero_iff] at hq
    by_cases h0 : q.2 = 0
    · exact (hy (mem_iUnion.2 ⟨x, q.1, by rw [← h0]⟩)).elim
    obtain ⟨t, θ, r, hr, rfl⟩ := exists_polar h0 hq
    refine ⟨_, hκ.notMem_tubeCores x (q := (t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      ?_ ?_, hglue x t θ r hr⟩
    · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2

end Regluing

variable {g f k : ℕ} {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space} {B B' : BottomTopTangle g f}
  {h : C(cubeExterior J, B.carrier)} {ν : Fin k → C(Circle × closedBall (0 : ℂ) 1, B.carrier)}

/-- Where the exterior meets a solid torus of a filling there is a point of the boundary of a
tube. -/
theorem AreTubesOf.exists_seam (hT : AreTubesOf S K J) (hh : Function.Injective h)
    (hoff : ∀ q j p, h q = ν j p → ‖(p.2 : ℂ)‖ = 1)
    (htor : ∀ (q : cubeExterior J) (j : Fin k) (t θ : ℝ),
      (q : Space) = J j (t, Circle.exp θ) → h q = ν j (Circle.exp θ,
        ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩))
    {q : cubeExterior J} {j : Fin k} {p : Circle × closedBall (0 : ℂ) 1} (e : h q = ν j p) :
    ∃ t θ : ℝ, (q : Space) = J j (t, Circle.exp θ) ∧ p = (Circle.exp θ,
      ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩) := by
  obtain ⟨t, θ, rfl⟩ := exists_angles (hoff q j p e)
  refine ⟨t, θ, ?_, rfl⟩
  exact congrArg Subtype.val (hh (e.trans (htor
    ⟨_, hT.circle_mem_cubeExterior j t (Circle.norm_coe _)⟩ j t θ rfl).symm))

/-- The cube off the tubes lies in the exterior of the circles. -/
theorem AreTubesOf.mem_cubeExterior_of_off (hT : AreTubesOf S K J) {q : Space}
    (hq : q ∈ standardCube \ tubeSet K J) : q ∈ cubeExterior J :=
  ⟨hq.1, fun hm => by
    obtain ⟨j, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 hm
    exact hq.2 (hT.mem_tubeSet_circle j t ((show ‖w‖ < 1 from hw).le.trans one_le_two))⟩

/-- The open cube off the tubes is open. -/
theorem AreTubesOf.isOpen_offTubes (hT : AreTubesOf S K J) :
    IsOpen (openCube \ tubeSet K J) := by
  have hp : ∀ i : Fin 3, Continuous fun q : Space => |q i| := fun i =>
    (PiLp.continuous_apply 2 _ i).abs
  refine IsOpen.sdiff ?_ hT.isCompact_tubeSet.isClosed
  simp only [openCube, ofPred_and]
  exact (isOpen_lt (hp 0) continuous_const).inter
    ((isOpen_lt (hp 1) continuous_const).inter (isOpen_lt (hp 2) continuous_const))

/-- The open cube off the tubes lies in the cube off the tubes. -/
theorem openCube_diff_tubeSet_subset : openCube \ tubeSet K J ⊆ standardCube \ tubeSet K J :=
  sdiff_subset_sdiff_left openCube_subset_standardCube

/-- Near the side of the cube there are no tubes. -/
theorem AreTubesOf.exists_side_gap (hT : AreTubesOf S K J) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ q : Space, 1 - ε < q 1 → q ∉ tubeSet K J := by
  have hlt : ∀ q ∈ tubeSet K J, q 1 < 1 := by
    rintro q (hq | hq)
    · obtain ⟨a, ⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ := mem_iUnion.1 hq
      rw [mem_closedBall_zero_iff] at hw
      have hy : ∀ b, (endPoint a b w : Space) 1 < 1 := fun b => by
        rw [coe_endPoint a b hw]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith [(abs_le.1 ((Complex.abs_re_le_norm w).trans hw)).1]
      rcases ht.1.eq_or_lt with rfl | h0
      · exact (hT.2.2.1 a w hw).1 ▸ hy false
      rcases ht.2.eq_or_lt with rfl | h1
      · exact (hT.2.2.1 a w hw).2 ▸ hy true
      · exact (abs_lt.1 (hT.2.2.2.1 a t ⟨h0, h1⟩ w hw).2.1).2
    · obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hq
      exact (abs_lt.1 (hT.2.2.2.2.1 j t w (mem_closedBall_zero_iff.1 hw)).1.2.1).2
  rcases (tubeSet K J).eq_empty_or_nonempty with h | h
  · exact ⟨1, ⟨one_pos, le_rfl⟩, fun q _ hm => by simp [h] at hm⟩
  obtain ⟨q₀, h₀, hmax⟩ := hT.isCompact_tubeSet.exists_isMaxOn h
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).continuousOn
  refine ⟨min (1 - q₀ 1) 1, ⟨lt_min (by linarith [hlt q₀ h₀]) one_pos, min_le_right _ _⟩,
    fun q hq hm => ?_⟩
  have : q 1 ≤ q₀ 1 := hmax hm
  linarith [min_le_left (1 - q₀ 1) 1]

/-- **The part of the cube off the tubes** is an open part of what is presented, its open part
being in the interior. -/
theorem AreTubesOf.exists_offTubes_embedding (hT : AreTubesOf S K J) (hh : Function.Injective h)
    (hall : (range h ∪ ⋃ j, range (ν j)) = univ)
    (hoff : ∀ q j p, h q = ν j p → ‖(p.2 : ℂ)‖ = 1)
    (htube : ∀ (q : cubeExterior J) (a : ArcIndex g f) (p : TubeDomain),
      (q : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) → h q = B.tube a p)
    (htor : ∀ (q : cubeExterior J) (j : Fin k) (t θ : ℝ),
      (q : Space) = J j (t, Circle.exp θ) → h q = ν j (Circle.exp θ,
        ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩))
    {M : Cobordism g f} {j : C(M.carrier, B.carrier)} (hj : IsEmbedding j)
    (hrange : range j = B.exterior) :
    ∃ e : Space → M.carrier, IsOpenEmbedding ((standardCube \ tubeSet K J).domRestrict e) ∧
      IsOpenEmbedding ((openCube \ tubeSet K J).domRestrict e) ∧
      MapsTo e (openCube \ tubeSet K J) (manifoldInterior 3 M.carrier) ∧
      ∀ q : cubeExterior J, (q : Space) ∈ standardCube \ tubeSet K J → j (e q) = h q := by
  classical
  set E := standardCube \ tubeSet K J
  have := M.connectedSpace
  have : CompactSpace (cubeExterior J) := isCompact_iff_compactSpace.1 hT.isCompact_cubeExterior
  have : T2Space B.carrier := B.isTopologicalManifold.2.1
  obtain ⟨m₀⟩ : Nonempty M.carrier := inferInstance
  let e : Space → M.carrier := fun q =>
    if hq : q ∈ cubeExterior J then Function.invFun j (h ⟨q, hq⟩)
    else m₀
  have hext : ∀ q : cubeExterior J, (q : Space) ∈ E → h q ∈ B.exterior := fun q hq hm => by
    obtain ⟨a, p, hp, e'⟩ := by
      simpa only [BottomTopTangle.openTube, mem_iUnion, mem_image] using hm
    have hK := hT.arc_mem_cubeExterior a p.1.2 (mem_closedBall_zero_iff.1 p.2.2)
    refine hq.2 ?_
    rw [congrArg Subtype.val (hh (e'.symm.trans (htube ⟨_, hK⟩ a p rfl).symm))]
    exact hT.mem_tubeSet_arc a p.1.2 (mem_closedBall_zero_iff.1 p.2.2)
  have he : ∀ q : cubeExterior J, (q : Space) ∈ E → j (e q) = h q := fun q hq => by
    simp only [e, dif_pos q.2, Subtype.coe_eta]
    exact Function.invFun_eq (hrange.ge (hext q hq))
  let E' : E → cubeExterior J := fun q => ⟨q, hT.mem_cubeExterior_of_off q.2⟩
  have hcomp : j ∘ E.domRestrict e = h ∘ E' := funext fun q => he (E' q) q.2
  have hemb : IsOpenEmbedding (E.domRestrict e) := by
    refine .of_continuous_injective_isOpenMap
      (hj.isInducing.continuous_iff.2 (hcomp ▸ h.continuous.comp (by fun_prop))) (fun q q' e' => ?_)
      fun W hW => ?_
    · exact Subtype.ext (congrArg (fun x : cubeExterior J => (x : Space))
        (hh (((congrFun hcomp q).symm.trans (congrArg j e')).trans (congrFun hcomp q'))))
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
    -- the image in the tangle is open
    have key : IsOpen (h '' (Subtype.val ⁻¹' (O ∩ E))) := by
      have hE : (Subtype.val ⁻¹' (O ∩ E) : Set (cubeExterior J)) =
          Subtype.val ⁻¹' (O ∩ (tubeSet K J)ᶜ) := by
        ext q
        simp [E, q.2.1]
      have hc : IsClosed (h '' (Subtype.val ⁻¹' (O ∩ E))ᶜ ∪ ⋃ i, range (ν i)) :=
        (h.continuous.isClosedMap _ (hE ▸ (isOpen_induced
          (hO.inter hT.isCompact_tubeSet.isClosed.isOpen_compl))).isClosed_compl).union
          (isClosed_iUnion_of_finite fun i => (isCompact_range (ν i).continuous).isClosed)
      convert hc.isOpen_compl using 1
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩ (⟨q', hq', e'⟩ | hm)
        · exact hq' (hh e' ▸ hq)
        · obtain ⟨i, p, e'⟩ := mem_iUnion.1 hm
          obtain ⟨t, θ, hq', -⟩ := hT.exists_seam hh hoff htor e'.symm
          exact (hq.2).2 (hq' ▸ hT.mem_tubeSet_circle i t ((Circle.norm_coe _).trans_le one_le_two))
      · intro hy
        rcases hall.ge (mem_univ y) with ⟨q, rfl⟩ | hm
        · exact ⟨q, not_not.1 fun hq => hy (Or.inl ⟨q, hq, rfl⟩), rfl⟩
        · exact (hy (Or.inr hm)).elim
    convert key.preimage j.continuous using 1
    ext m
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨E' q, ⟨hq, q.2⟩, (congrFun hcomp q).symm⟩
    · rintro ⟨q, hq, e'⟩
      exact ⟨⟨q, hq.2⟩, hq.1, hj.injective ((he q hq.2).trans e')⟩
  have hE : IsOpenEmbedding ((openCube \ tubeSet K J).domRestrict e) :=
    hemb.comp (f := inclusion openCube_diff_tubeSet_subset) (.inclusion _
      (hT.isOpen_offTubes.preimage continuous_subtype_val))
  exact ⟨e, hemb, hE, fun q hq => (mem_manifoldInterior_iff_of_embedding hT.isOpen_offTubes hE hq).2
    (mem_manifoldInterior_euclidean q), he⟩

/-- **The orientation of the open cube in what is presented.** An embedding of the cube off the
tubes which is compatible with the boundary carries the orientation of three-space to that of
the cobordism on each connected open part which comes close to the side. -/
theorem AreTubesOf.exists_carries_of_side (hT : AreTubesOf S K J) {M : Cobordism g f}
    {j : C(M.carrier, B.carrier)} (hj : Function.Injective j)
    (hside : ∀ p, j (M.side p) = B.side p)
    (hpar : ∀ (q : cubeExterior J) (q' : modelSurface 0 0), (q : Space) = q' → h q = B.param q')
    {e : Space → M.carrier} (he : IsOpenEmbedding ((standardCube \ tubeSet K J).domRestrict e))
    (hint : MapsTo e (openCube \ tubeSet K J) (manifoldInterior 3 M.carrier))
    (hje : ∀ q : cubeExterior J, (q : Space) ∈ standardCube \ tubeSet K J → j (e q) = h q) :
    ∃ ε > (0 : ℝ), ∀ U, IsOpen U → IsPreconnected U → U ⊆ openCube \ tubeSet K J →
      (∃ q ∈ U, 1 - ε < q 1) → ∀ x ∈ U, Carries spaceClass (localClass M.orientation) e x := by
  obtain ⟨ε, ⟨hε, hε1⟩, hgap⟩ := hT.exists_side_gap
  refine ⟨ε, hε, ?_⟩
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  have hν := isFamilyOn_localClass M.orientation hM
  let A : Space → Space := fun q => !₂[q 0, 1 - ε * (1 - q 2), 3 - 4 * q 1]
  let A' : Space → Space := fun q => !₂[q 0, (3 - q 2) / 4, 1 - (1 - q 1) / ε]
  have hA'A : ∀ q, A' (A q) = q := fun q => by
    ext i
    fin_cases i <;> simp [A, A', hε.ne']
  have hAA' : ∀ q, A (A' q) = q := fun q => by
    ext i
    fin_cases i <;> simp [A, A'] <;> field_simp <;> ring
  have hA : MapsTo A patchBox (standardCube \ tubeSet K J) := fun q hq => by
    have h1 : ε * (1 - q 2) < ε := mul_lt_of_lt_one_right hε (by linarith [hq.2.2.1])
    have h2 : 0 ≤ ε * (1 - q 2) := mul_nonneg hε.le (by linarith [hq.2.2.2])
    refine ⟨⟨?_, ?_, ?_⟩, hgap _ (by simpa [A] using h1)⟩
    · simpa [A] using (abs_lt.2 ⟨hq.1.1, hq.1.2⟩).le
    · exact abs_le.2 ⟨by simp [A]; linarith, by simp [A]; linarith⟩
    · simpa [A] using (abs_lt.2 (Cobordism.sideHeight_mem hq)).le
  have hAemb : IsOpenEmbedding (patchBox.domRestrict (e ∘ A)) := by
    refine he.comp (f := fun q : patchBox => (⟨A q, hA q.2⟩ : ↑(standardCube \ tubeSet K J)))
      ⟨IsEmbedding.of_comp (by fun_prop) (g := fun x : ↑(standardCube \ tubeSet K J) => A' x)
        (by fun_prop) (by simpa [Function.comp_def, hA'A] using IsEmbedding.subtypeVal), ?_⟩
    have hr : range (fun q : patchBox => (⟨A q, hA q.2⟩ : ↑(standardCube \ tubeSet K J))) =
        Subtype.val ⁻¹' {p : Space | p 0 ∈ Ioo (-1) 1 ∧ 1 - ε < p 1 ∧ p 2 ∈ Ioo (-1) 1} := by
      ext ⟨p, hp⟩
      constructor
      · rintro ⟨⟨q, hq⟩, e'⟩
        obtain rfl : A q = p := congrArg Subtype.val e'
        exact ⟨by simpa [A] using hq.1, by
          simpa [A] using mul_lt_of_lt_one_right hε (by linarith [hq.2.2.1] : 1 - q 2 < 1),
          by simpa [A] using Cobordism.sideHeight_mem hq⟩
      · rintro ⟨h0, h1, h2⟩
        have hy := (abs_le.1 hp.1.2.1).2
        refine ⟨⟨A' p, ⟨by simpa [A'] using h0, ⟨by simp [A']; linarith [h2.2],
          by simp [A']; linarith [h2.1]⟩, ⟨?_, ?_⟩⟩⟩, Subtype.ext (hAA' p)⟩
        · simp only [A', Matrix.cons_val]
          rw [sub_pos, div_lt_one hε]
          linarith
        · simp only [A', Matrix.cons_val]
          linarith [div_nonneg (sub_nonneg.2 hy) hε.le]
    rw [hr]
    exact ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2)))).preimage continuous_subtype_val
  have hφ : IsFacePatch M.sideFace (e ∘ A) := by
    refine ⟨continuousOn_iff_continuous_domRestrict.2 hAemb.continuous, hAemb, fun q hq h2 => ?_⟩
    refine hj ((hje ⟨A q, hT.mem_cubeExterior_of_off (hA hq)⟩ (hA hq)).trans ?_)
    rw [Cobordism.sideFace, hside]
    refine hpar _ _ ?_
    show A q = (sidePoint (q 0, 3 - 4 * q 1) : Space)
    rw [sidePoint_apply (Ioo_subset_Icc_self hq.1)
      (Ioo_subset_Icc_self (Cobordism.sideHeight_mem hq))]
    simp [A, h2]
  obtain ⟨ψ, hψ, hc⟩ := M.exists_sidePatch_positive
  intro U hU hUc hUE ⟨q, hqU, hq⟩ x hx
  have hUemb : IsOpenEmbedding (U.domRestrict e) :=
    he.comp (f := inclusion (hUE.trans openCube_diff_tubeSet_subset))
      (.inclusion _ (hU.preimage continuous_subtype_val))
  refine LocalDegree.carries_of_carries (isFamilyOn_spaceClass.mono hU (subset_univ _)) hν hUc
    hUemb (fun y hy => hint (hUE hy)) hqU ?_ hx
  obtain ⟨h0, h1, h2⟩ := (hUE hqU).1
  have hpi : A' q ∈ patchInterior := by
    refine ⟨by simpa [A'] using abs_lt.1 h0, ⟨by simp [A']; linarith [(abs_lt.1 h2).2],
      by simp [A']; linarith [(abs_lt.1 h2).1]⟩, ⟨?_, ?_⟩⟩
    · simp only [A', Matrix.cons_val]
      rw [sub_pos, div_lt_one hε]
      linarith
    · simp only [A', Matrix.cons_val]
      linarith [div_pos (sub_pos.2 (abs_lt.1 h1).2) hε]
  have hAc : Carries spaceClass spaceClass A' q := by
    refine (carries_spaceClass_affine !![1, 0, 0; 0, 0, -1 / 4; 0, 1 / ε, 0]
      (by simp [Matrix.det_fin_three]; linarith [inv_pos.2 hε]) !₂[0, 3 / 4, 1 - 1 / ε] q).congr
      (Filter.Eventually.of_forall fun p => ?_)
    ext i
    fin_cases i <;> simp [A', Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  exact (hAc.comp (hφ.carries hψ hM hν hc hpi)).congr
    (Filter.Eventually.of_forall fun p => congrArg e (hAA' p))

variable {K' : ArcIndex g f → ℝ × ℂ → Space} {J' : Fin k → ℝ × ℂ → Space}
  {h' : C(cubeExterior J', B'.carrier)}
  {ν' : Fin k → C(Circle × closedBall (0 : ℂ) 1, B'.carrier)}

/-- A map of the cube off a closed set, compatible with the boundaries of the tubes, gives a map
of the filled tangles off that set. -/
theorem AreTubesOf.exists_filling_map (hT : AreTubesOf S K J) (hh : Function.Injective h)
    (hν : Function.Injective fun p : Fin k × (Circle × closedBall (0 : ℂ) 1) => ν p.1 p.2)
    (hall : (range h ∪ ⋃ j, range (ν j)) = univ)
    (hoff : ∀ q j p, h q = ν j p → ‖(p.2 : ℂ)‖ = 1)
    (htor : ∀ (q : cubeExterior J) (j : Fin k) (t θ : ℝ),
      (q : Space) = J j (t, Circle.exp θ) → h q = ν j (Circle.exp θ,
        ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩))
    (htor' : ∀ (q : cubeExterior J') (j : Fin k) (t θ : ℝ),
      (q : Space) = J' j (t, Circle.exp θ) → h' q = ν' j (Circle.exp θ,
        ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩))
    {C : Set Space} (hC : IsClosed C) {F : Space → Space} (hF : ContinuousOn F Cᶜ)
    (hFm : ∀ q ∈ cubeExterior J, q ∉ C → F q ∈ cubeExterior J')
    (hFJ : ∀ j t θ, F (J j (t, Circle.exp θ)) = J' j (t, Circle.exp θ)) :
    ∃ Φ : B.carrier → B'.carrier, ContinuousOn Φ (h '' (Subtype.val ⁻¹' C))ᶜ ∧
      (∀ (q : cubeExterior J) (hq : (q : Space) ∉ C), Φ (h q) = h' ⟨F q, hFm q q.2 hq⟩) ∧
      ∀ j p, h '' (Subtype.val ⁻¹' C) ⊆ (range (ν j))ᶜ → Φ (ν j p) = ν' j p := by
  classical
  have : CompactSpace (cubeExterior J) := isCompact_iff_compactSpace.1 hT.isCompact_cubeExterior
  have : T2Space B.carrier := B.isTopologicalManifold.2.1
  have := B'.connectedSpace
  obtain ⟨b₀⟩ : Nonempty B'.carrier := inferInstance
  let X := cubeExterior J ⊕ Fin k × (Circle × closedBall (0 : ℂ) 1)
  let π : X → B.carrier := Sum.elim h fun x => ν x.1 x.2
  have hπc : Continuous π :=
    h.continuous.sumElim (continuous_prod_of_discrete_left.2 fun j => (ν j).continuous)
  have hπs : Function.Surjective π := fun y => by
    rcases hall.ge (mem_univ y) with ⟨q, rfl⟩ | hy
    · exact ⟨.inl q, rfl⟩
    · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hy
      exact ⟨.inr (j, p), rfl⟩
  let G : X → B'.carrier := Sum.elim
    (fun q => if hq : F q ∈ cubeExterior J' then h' ⟨F q, hq⟩ else b₀) fun x => ν' x.1 x.2
  have hGl : ∀ (q : cubeExterior J) (hq : (q : Space) ∉ C),
      G (.inl q) = h' ⟨F q, hFm q q.2 hq⟩ := fun q hq => dif_pos (hFm q q.2 hq)
  set Ω := (h '' (Subtype.val ⁻¹' C))ᶜ with hΩ
  have hΩC : ∀ q : cubeExterior J, h q ∈ Ω → (q : Space) ∉ C := fun q hq hm => hq ⟨q, hm, rfl⟩
  have hmix : ∀ q j p, h q = ν j p → h q ∈ Ω → G (.inl q) = G (.inr (j, p)) := fun q j p e hq => by
    obtain ⟨t, θ, hq', rfl⟩ := hT.exists_seam hh hoff htor e
    rw [hGl q (hΩC q hq)]
    exact htor' _ j t θ ((congrArg F hq').trans (hFJ j t θ))
  have hwell : ∀ x y, π x = π y → π x ∈ Ω → G x = G y := by
    rintro (q | ⟨j, p⟩) (q' | ⟨j', p'⟩) hxy hx
    · rw [hh hxy]
    · exact hmix q j' p' hxy hx
    · exact (hmix q' j p hxy.symm (hxy ▸ hx : π (.inl q') ∈ Ω)).symm
    · rw [hν (a₁ := (j, p)) (a₂ := (j', p')) hxy]
  let Φ : B.carrier → B'.carrier := G ∘ Function.surjInv hπs
  have hΦ : ∀ x, π x ∈ Ω → Φ (π x) = G x := fun x hx =>
    hwell _ _ (Function.surjInv_eq hπs _) (by rwa [Function.surjInv_eq hπs])
  have hΩo : IsOpen Ω :=
    (h.continuous.isClosedMap _ (hC.preimage continuous_subtype_val)).isOpen_compl
  refine ⟨Φ, ?_, fun q hq => ?_, fun j p hd => hΦ (.inr (j, p)) fun hm => hd hm (mem_range_self p)⟩
  · rw [continuousOn_iff_continuous_domRestrict,
      ((hπc.isClosedMap.isQuotientMap hπc hπs).restrictPreimage_isOpen hΩo).continuous_iff,
      show Ω.domRestrict Φ ∘ Ω.restrictPreimage π = fun x => G x.1 from
        funext fun x => hΦ x.1 x.2, continuous_iff_continuousAt]
    rintro ⟨x, hx⟩
    refine ContinuousAt.comp (g := G) ?_ continuousAt_subtype_val
    rcases x with q | p
    · refine IsOpenEmbedding.inl.continuousAt_iff.1 ?_
      refine ContinuousOn.continuousAt (s := {q : cubeExterior J | (q : Space) ∈ Cᶜ}) ?_
        ((hC.isOpen_compl.preimage continuous_subtype_val).mem_nhds (hΩC q hx))
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (h'.continuous.comp
        ((hF.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun q => q.2).subtype_mk fun q => hFm _ q.1.2 q.2)) fun q => (hGl q.1 q.2).symm
    · refine IsOpenEmbedding.inr.continuousAt_iff.1 ?_
      exact (continuous_prod_of_discrete_left.2 fun j => (ν' j).continuous).continuousAt
  · exact (hΦ (.inl q) fun ⟨q', hq', e⟩ => hq (by rwa [hh e] at hq')).trans (hGl q hq)

/-- **A regluing in the part of the cube off the tubes is a surgery of what is presented.** Some
open embedding `e` of this part into the interior of the cobordism carries every such regluing to
a surgery whose result is presented by the tangle filled by the new tubes. -/
theorem IsFilledBy.exists_surgery_of_regluing (hT : AreTubesOf S K J) (hB : IsFilledBy K J B)
    {M : Cobordism g f} (hM : B.Presents M) :
    ∃ e : Space → M.carrier, IsOpenEmbedding ((openCube \ tubeSet K J).domRestrict e) ∧
      MapsTo e (openCube \ tubeSet K J) (manifoldInterior 3 M.carrier) ∧
      (∃ ε > (0 : ℝ), ∀ U, IsOpen U → IsPreconnected U → U ⊆ openCube \ tubeSet K J →
        (∃ q ∈ U, 1 - ε < q 1) → ∀ x ∈ U,
          Carries spaceClass (localClass M.orientation) e x) ∧
      ∀ {ι : Type} [Finite ι] {κ τ : ι → ℝ × ℂ → Space} {F : Space → Space}
        {S' : FramedTangleB (g + f) k} {K' : ArcIndex g f → ℝ × ℂ → Space}
        {J' : Fin k → ℝ × ℂ → Space} {B' : BottomTopTangle g f},
        IsOpenSolidTori κ → IsTopologicalRegluing κ F τ → (∀ q ∉ openCube, F q = q) →
        (∀ x, MapsTo (κ x) (univ ×ˢ ball 0 1) (openCube \ tubeSet K J)) →
        (∀ x, MapsTo (τ x) (univ ×ˢ ball 0 1) openCube) →
        AreTubesOf S' K' J' → IsFilledBy K' J' B' →
        (∀ a t w, t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 2 → K' a (t, w) = F (K a (t, w))) →
        (∀ j t w, ‖w‖ ≤ 2 → J' j (t, w) = F (J j (t, w))) →
        ∃ N : Cobordism g f, IsSurgeryRelBoundary (fun x => e ∘ κ x) M.param N.param ∧
          B'.Presents N := by
  classical
  obtain ⟨h, ν, hh, hν, hall, hoff, hpar, htube, htor⟩ := hB
  obtain ⟨j, hj, hrange, hside, hbot, hhandle, htop, hloop⟩ := hM
  obtain ⟨e, heW, he, heI, hjeW⟩ := hT.exists_offTubes_embedding hh hall hoff htube htor hj hrange
  refine ⟨e, he, heI, hT.exists_carries_of_side hj.injective hside hpar heW heI hjeW, ?_⟩
  have hje : ∀ q : cubeExterior J, (q : Space) ∈ openCube \ tubeSet K J → j (e q) = h q :=
    fun q hq => hjeW q (openCube_diff_tubeSet_subset hq)
  intro ι _ κ τ F S' K' J' B' hκ hreg hfix hκE hτO hT' hB' hKF hJF
  obtain ⟨h', ν', hh', hν', hall', hoff', hpar', htube', htor'⟩ := hB'
  set E := openCube \ tubeSet K J
  set C := tubeCores κ
  have h0 : ∀ s : ℝ, ((s, 0) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 := fun s =>
    ⟨trivial, mem_ball_self one_pos⟩
  have hCE : C ⊆ E := fun q hq => by
    obtain ⟨x, s, rfl⟩ := by simpa [C, tubeCores] using hq
    exact hκE x (h0 s)
  have hC : IsCompact C := hκ.isCompact_tubeCores
  have hFimg := hreg.image_compl_tubeCores hκ
  obtain ⟨hFemb, hτ, hτout, -, hglue⟩ := hreg
  have hFc : ContinuousOn F Cᶜ := continuousOn_iff_continuous_domRestrict.2 hFemb.continuous
  have hFi : InjOn F Cᶜ := injOn_iff_injective.2 hFemb.injective
  have hKC : ∀ {a t w}, t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 2 → K a (t, w) ∉ C := fun ht hw hm =>
    (hCE hm).2 (hT.mem_tubeSet_arc _ ht hw)
  have hJC : ∀ {i t w}, ‖w‖ ≤ 2 → J i (t, w) ∉ C := fun hw hm =>
    (hCE hm).2 (hT.mem_tubeSet_circle _ _ hw)
  have hFcube : ∀ q ∉ C, F q ∈ openCube → q ∈ openCube := fun q _ hq =>
    not_not.1 fun hn => hn (hfix q hn ▸ hq)
  have hFcube' : ∀ q ∉ C, q ∈ openCube → F q ∈ openCube := fun q hq hqo =>
    not_not.1 fun hn => hn <| by
      have hn' : F q ∉ C := fun hm => hn (hCE hm).1
      rw [hFi hn' hq (hfix _ hn)]
      exact hqo
  have hFm : ∀ q ∈ cubeExterior J, q ∉ C → F q ∈ cubeExterior J' := fun q hq hqC => by
    refine ⟨?_, fun hm => ?_⟩
    · by_cases hqo : q ∈ openCube
      · exact openCube_subset_standardCube (hFcube' q hqC hqo)
      · exact (hfix q hqo).symm ▸ hq.1
    · obtain ⟨i, ⟨t, w⟩, hw, e'⟩ := mem_iUnion.1 hm
      have hw2 : ‖w‖ ≤ 2 := (show ‖w‖ < 1 from hw).le.trans one_le_two
      rw [hJF i t w hw2] at e'
      exact hq.2 (mem_iUnion.2 ⟨i, (t, w), hw, hFi (hJC hw2) hqC e'⟩)
  have hFJ : ∀ i t θ, F (J i (t, Circle.exp θ)) = J' i (t, Circle.exp θ) := fun i t θ =>
    (hJF i t _ ((Circle.norm_coe _).trans_le one_le_two)).symm
  obtain ⟨Φ, hΦc, hΦh, hΦν⟩ :=
    hT.exists_filling_map hh hν hall hoff htor htor' hC.isClosed hFc hFm hFJ
  set Ω := (h '' (Subtype.val ⁻¹' C))ᶜ
  have hΩh : ∀ q : cubeExterior J, (q : Space) ∉ C → h q ∈ Ω := fun q hq ⟨q', hq', e'⟩ =>
    hq (hh e' ▸ hq')
  have hνC : ∀ i, h '' (Subtype.val ⁻¹' C) ⊆ (range (ν i))ᶜ := by
    rintro i _ ⟨q, hq, rfl⟩ ⟨p, e'⟩
    obtain ⟨t, θ, hq', -⟩ := hT.exists_seam hh hoff htor e'.symm
    exact hJC ((Circle.norm_coe _).trans_le one_le_two) (hq' ▸ (show (q : Space) ∈ C from hq))
  have hΩν : ∀ i p, ν i p ∈ Ω := fun i p hm => hνC i hm (mem_range_self p)
  -- the tubes and the boundary
  have hΦtube : ∀ a p, B.tube a p ∈ Ω ∧ Φ (B.tube a p) = B'.tube a p := fun a p => by
    have hw : ‖(p.2 : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 p.2.2
    let q : cubeExterior J := ⟨_, hT.arc_mem_cubeExterior a p.1.2 hw⟩
    have hq : (q : Space) ∉ C := hKC p.1.2 hw
    rw [← htube q a p rfl]
    exact ⟨hΩh q hq, (hΦh q hq).trans (htube' _ a p (hKF a _ _ p.1.2 hw).symm)⟩
  have hΦpar : ∀ q', B.param q' ∈ Ω ∧ Φ (B.param q') = B'.param q' := fun q' => by
    obtain ⟨hcube, hopen⟩ := mem_modelSurface_zero.1 q'.2
    let q : cubeExterior J := ⟨q', hT.boundary_mem_cubeExterior hcube hopen⟩
    have hq : (q : Space) ∉ C := fun hm => hopen (hCE hm).1
    rw [← hpar q q' rfl]
    exact ⟨hΩh q hq, (hΦh q hq).trans (hpar' _ q' (hfix _ hopen))⟩
  have hΦi : InjOn Φ Ω := by
    have hcase : ∀ b ∈ Ω, (∃ q : cubeExterior J, (q : Space) ∉ C ∧ h q = b) ∨
        ∃ i p, ν i p = b := fun b hb => by
      rcases hall.ge (mem_univ b) with ⟨q, rfl⟩ | hm
      · exact .inl ⟨q, fun hq => hb ⟨q, hq, rfl⟩, rfl⟩
      · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hm
        exact .inr ⟨i, p, rfl⟩
    have hmix : ∀ (q : cubeExterior J) (_ : (q : Space) ∉ C) i p,
        Φ (h q) = Φ (ν i p) → h q = ν i p := fun q hq i p e' => by
      rw [hΦh q hq, hΦν i p (hνC i)] at e'
      obtain ⟨t, θ, hq', rfl⟩ := hT'.exists_seam hh' hoff' htor' e'
      exact htor q i t θ (hFi hq (hJC ((Circle.norm_coe _).trans_le one_le_two))
        (hq'.trans (hFJ i t θ).symm))
    intro b hb b' hb' e'
    rcases hcase b hb with ⟨q, hq, rfl⟩ | ⟨i, p, rfl⟩ <;>
      rcases hcase b' hb' with ⟨q', hq', rfl⟩ | ⟨i', p', rfl⟩
    · rw [hΦh q hq, hΦh q' hq'] at e'
      exact congrArg h (Subtype.ext (hFi hq hq' (congrArg Subtype.val (hh' e'))))
    · exact hmix q hq i' p' e'
    · exact (hmix q' hq' i p e'.symm).symm
    · rw [hΦν i p (hνC i), hΦν i' p' (hνC i')] at e'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hν' (a₁ := (i, p)) (a₂ := (i', p')) e')
      rfl
  have hΦext : ∀ b ∈ Ω, b ∈ B.exterior ↔ Φ b ∈ B'.exterior := fun b hb => by
    simp only [BottomTopTangle.exterior, BottomTopTangle.openTube, mem_compl_iff, mem_iUnion,
      mem_image]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨a, p, hp, rfl⟩
      exact ⟨a, p, hp, (hΦtube a p).2.symm⟩
    · rintro ⟨a, p, hp, e'⟩
      exact ⟨a, p, hp, hΦi (hΦtube a p).1 hb ((hΦtube a p).2.trans e')⟩
  -- the new solid tori in the exterior
  let h₀ : Space → B'.carrier := fun y =>
    if hy : y ∈ cubeExterior J' then h' ⟨y, hy⟩ else B'.param (facePoint true 0 (-1))
  have hτE : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      τ x q ∈ cubeExterior J' ∧ h₀ (τ x q) ∈ B'.exterior := by
    intro x q hq
    have hne : ∀ y, y ∉ C → y ∈ tubeSet K J → F y ≠ τ x q := fun y hy hys e' => by
      by_cases h1 : q.2 = 0
      · exact hτout x q.1 ⟨y, hy, e'.trans (by rw [← h1])⟩
      obtain ⟨t, θ, r, hr, rfl⟩ := exists_polar h1 (mem_ball_zero_iff.1 hq.2)
      have hd : ((t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) : ℝ × ℂ).2 ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)
      have hd1 : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
        simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1] using hr.2
      rw [← hglue x t θ r hr] at e'
      exact (hκE x ⟨trivial, mem_ball_zero_iff.2 hd1⟩).2
        (hFi hy (hκ.notMem_tubeCores x hd hd1) e' ▸ hys)
    have hmem : τ x q ∈ cubeExterior J' := ⟨openCube_subset_standardCube (hτO x hq), fun hm => by
      obtain ⟨i, ⟨t, w⟩, hw, e'⟩ := mem_iUnion.1 hm
      have hw2 : ‖w‖ ≤ 2 := (show ‖w‖ < 1 from hw).le.trans one_le_two
      exact hne _ (hJC hw2) (hT.mem_tubeSet_circle i t hw2) ((hJF i t w hw2).symm.trans e')⟩
    refine ⟨hmem, fun hm => ?_⟩
    obtain ⟨a, p, hp, e'⟩ := by
      simpa only [BottomTopTangle.openTube, mem_iUnion, mem_image] using hm
    have hw : ‖(p.2 : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 p.2.2
    simp only [h₀, dif_pos hmem, ← htube' ⟨_, hT'.arc_mem_cubeExterior a p.1.2 hw⟩ a p rfl] at e'
    exact hne _ (hKC p.1.2 hw) (hT.mem_tubeSet_arc a p.1.2 hw)
      ((hKF a _ _ p.1.2 hw).symm.trans (congrArg Subtype.val (hh' e')))
  -- the surgery
  obtain ⟨N, hκM, hoffM, φ, η, ⟨hφ, hη, hηout, hNall, hNglue⟩, hparam⟩ :=
    M.exists_isSurgeryRelBoundary (fun x => e ∘ κ x)
      (fun x => (continuousOn_iff_continuous_domRestrict.2 he.continuous).comp (hκ.1 x).1 (hκE x))
      fun x x' q hq q' hq' =>
        ((injOn_iff_injective.2 he.injective).eq_iff (hκE x hq) (hκE x' hq')).trans
          (hκ.2 x x' q hq q' hq')
  set CM := tubeCores fun x => e ∘ κ x with hCMdef
  have hCM : CM = e '' C := Clasper.GraphClasper.tubeCores_comp κ e
  have hCMo : IsClosed CM := by
    have := M.isTopologicalManifold.t2Space
    rw [hCM]
    exact (hC.image_of_continuousOn
      ((continuousOn_iff_continuous_domRestrict.2 he.continuous).mono hCE)).isClosed
  have hjΩ : ∀ m ∉ CM, j m ∈ Ω := fun m hm ⟨q, hq, e'⟩ => hm <| by
    rw [hCM]
    exact ⟨q, hq, hj.injective ((hje q (hCE hq)).trans e')⟩
  have hjext : ∀ m, j m ∈ B.exterior := fun m => hrange.le (mem_range_self m)
  -- a point of a new torus off its core comes from the complement
  have hpolar : ∀ x q, q.2 ≠ 0 → ‖q.2‖ < 1 → ∃ m ∉ CM, φ m = η x q ∧
      Φ (j m) = h₀ (τ x q) := fun x q h1 h2 => by
    obtain ⟨t, θ, r, hr, rfl⟩ := exists_polar h1 h2
    set c : ℝ × ℂ := (t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    have hc0 : c.2 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)
    have hc1 : ‖c.2‖ < 1 := by simpa [c, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1] using hr.2
    have hcE : κ x c ∈ E := hκE x ⟨trivial, mem_ball_zero_iff.2 hc1⟩
    refine ⟨e (κ x c), hκM.notMem_tubeCores x hc0 hc1, hNglue x t θ r hr, ?_⟩
    let q₀ : cubeExterior J := ⟨_, hT.mem_cubeExterior_of_off (openCube_diff_tubeSet_subset hcE)⟩
    rw [show j (e (κ x c)) = h q₀ from hje q₀ hcE,
      hΦh q₀ (hκ.notMem_tubeCores x hc0 hc1), ← hglue x t θ r hr]
    show _ = if hy : F (q₀ : Space) ∈ cubeExterior J' then h' ⟨_, hy⟩ else _
    rw [dif_pos (hFm _ q₀.2 (hκ.notMem_tubeCores x hc0 hc1))]
  let jN : N.carrier → B'.carrier := fun y =>
    if hy : ∃ z : ι × ℝ × ℂ, ‖z.2.2‖ < 1 ∧ η z.1 z.2 = y then h₀ (τ hy.choose.1 hy.choose.2)
    else Φ (j ((have := M.connectedSpace; Function.invFunOn φ CMᶜ) y))
  have hjη : ∀ x q, ‖(q : ℝ × ℂ).2‖ < 1 → jN (η x q) = h₀ (τ x q) := fun x q hq => by
    have hy : ∃ z : ι × ℝ × ℂ, ‖z.2.2‖ < 1 ∧ η z.1 z.2 = η x q := ⟨(x, q), hq, rfl⟩
    obtain ⟨h1, h2⟩ := hy.choose_spec
    simp only [jN, dif_pos hy]
    refine congrArg h₀ ((hτ.2 _ x _ ⟨trivial, mem_ball_zero_iff.2 h1⟩ q
      ⟨trivial, mem_ball_zero_iff.2 hq⟩).2 ?_)
    exact (hη.2 _ x _ ⟨trivial, mem_ball_zero_iff.2 h1⟩ q ⟨trivial, mem_ball_zero_iff.2 hq⟩).1 h2
  have hφi : InjOn φ CMᶜ := injOn_iff_injective.2 hφ.injective
  have hjφ : ∀ m ∉ CM, jN (φ m) = Φ (j m) := fun m hm => by
    by_cases hy : ∃ z : ι × ℝ × ℂ, ‖z.2.2‖ < 1 ∧ η z.1 z.2 = φ m
    · obtain ⟨⟨x, q⟩, h1, h2⟩ := hy
      rw [← h2, hjη x q h1]
      have h3 : q.2 ≠ 0 := fun h3 => hηout x q.1 ⟨m, hm, by rw [← h2, ← h3]⟩
      obtain ⟨m', hm', e1, e2⟩ := hpolar x q h3 h1
      rw [← e2, hφi hm' hm (e1.trans h2)]
    · simp only [jN, dif_neg hy]
      have := M.connectedSpace
      rw [(InjOn.leftInvOn_invFunOn hφi) hm]
  have hcov : ∀ y, (∃ m ∉ CM, φ m = y) ∨ ∃ x s, η x (s, 0) = y := fun y => by
    rcases hNall.ge (mem_univ y) with hy | hy
    · exact .inl hy
    obtain ⟨x, q, ⟨-, hq⟩, rfl⟩ := mem_iUnion.1 hy
    by_cases h1 : q.2 = 0
    · exact .inr ⟨x, q.1, by rw [← h1]⟩
    · obtain ⟨m, hm, e', -⟩ := hpolar x q h1 (mem_ball_zero_iff.1 hq)
      exact .inl ⟨m, hm, e'⟩
  have hh₀ : ContinuousOn h₀ (cubeExterior J') := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact h'.continuous.congr fun y => by simp [h₀, y.2]
  have hjc : Continuous jN := continuous_iff_continuousAt.2 fun y => by
    rcases hcov y with ⟨m, hm, rfl⟩ | ⟨x, s, rfl⟩
    · refine (hφ.continuousAt_iff (x := (⟨m, hm⟩ : ↥CMᶜ))).1 ?_
      refine (Continuous.congr (hΦc.comp_continuous (j.continuous.comp continuous_subtype_val)
        fun p => hjΩ p.1 p.2) fun p => ?_).continuousAt
      exact (hjφ p.1 p.2).symm
    · let p : ↥((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) := ⟨(s, 0), h0 s⟩
      have hc : ContinuousAt (jN ∘ ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (η x)) p := by
        refine (Continuous.congr (hh₀.comp_continuous
          (hτ.1 x).1.domRestrict fun q => (hτE x q.1 q.2).1) fun q => ?_).continuousAt
        exact (hjη x q.1 (mem_ball_zero_iff.1 q.2.2)).symm
      exact (Filter.tendsto_map'_iff.2 hc).mono_left ((hη.1 x).2.nhds_le p)
  have hji : Function.Injective jN := by
    have hmix : ∀ m ∉ CM, ∀ x s, jN (φ m) ≠ jN (η x (s, 0)) := fun m hm x s e' => by
      rw [hjφ m hm, hjη x _ (by simp)] at e'
      simp only [h₀, dif_pos (hτE x _ (h0 s)).1] at e'
      rcases hall.ge (mem_univ (j m)) with ⟨q, hq⟩ | hq
      · have hqC : (q : Space) ∉ C := fun hm' => hjΩ m hm ⟨q, hm', hq⟩
        rw [← hq, hΦh q hqC] at e'
        exact hτout x s ⟨q, hqC, congrArg Subtype.val (hh' e')⟩
      · obtain ⟨i, p, hp⟩ := mem_iUnion.1 hq
        rw [← hp, hΦν i p (hνC i)] at e'
        obtain ⟨t, θ, hq', -⟩ := hT'.exists_seam hh' hoff' htor' e'.symm
        exact hτout x s ⟨_, hJC ((Circle.norm_coe _).trans_le one_le_two),
          (hFJ i t θ).trans hq'.symm⟩
    intro y y' e'
    rcases hcov y with ⟨m, hm, rfl⟩ | ⟨x, s, rfl⟩ <;>
      rcases hcov y' with ⟨m', hm', rfl⟩ | ⟨x', s', rfl⟩
    · rw [hjφ m hm, hjφ m' hm'] at e'
      rw [hj.injective (hΦi (hjΩ m hm) (hjΩ m' hm') e')]
    · exact (hmix m hm x' s' e').elim
    · exact (hmix m' hm' x s e'.symm).elim
    · rw [hjη x _ (by simp), hjη x' _ (by simp)] at e'
      simp only [h₀, dif_pos (hτE x _ (h0 s)).1, dif_pos (hτE x' _ (h0 s')).1] at e'
      exact (hη.2 x x' _ (h0 s) _ (h0 s')).2
        ((hτ.2 x x' _ (h0 s) _ (h0 s')).1 (congrArg Subtype.val (hh' e')))
  have hjrange : range jN = B'.exterior := by
    refine Subset.antisymm ?_ fun b hb => ?_
    · rintro _ ⟨y, rfl⟩
      rcases hcov y with ⟨m, hm, rfl⟩ | ⟨x, s, rfl⟩
      · rw [hjφ m hm]
        exact (hΦext _ (hjΩ m hm)).1 (hjext m)
      · rw [hjη x _ (by simp)]
        exact (hτE x _ (h0 s)).2
    · have hpre : ∀ b₀ ∈ Ω, Φ b₀ = b → b ∈ range jN := fun b₀ hb₀ e' => by
        obtain ⟨m, rfl⟩ := hrange.ge ((hΦext b₀ hb₀).2 (e' ▸ hb))
        refine ⟨φ m, (hjφ m fun hm => ?_).trans e'⟩
        rw [hCM] at hm
        obtain ⟨q, hq, rfl⟩ := hm
        exact hb₀ ⟨⟨q, hT.mem_cubeExterior_of_off (openCube_diff_tubeSet_subset (hCE hq))⟩, hq,
          (hje _ (hCE hq)).symm⟩
      rcases hall'.ge (mem_univ b) with ⟨y, rfl⟩ | hy
      · by_cases hy : (y : Space) ∈ tubeCores τ
        · obtain ⟨x, s, hs⟩ := by simpa [tubeCores] using hy
          exact ⟨η x (s, 0), by
            rw [hjη x _ (by simp)]
            simp only [h₀, dif_pos (hτE x _ (h0 s)).1]
            exact congrArg h' (Subtype.ext hs)⟩
        · obtain ⟨q, hq, hFq⟩ := hFimg.ge hy
          have hqo : q ∈ cubeExterior J := by
            refine ⟨?_, fun hm => ?_⟩
            · by_cases hqo : q ∈ openCube
              · exact openCube_subset_standardCube hqo
              · rw [← hfix q hqo, hFq]; exact y.2.1
            · obtain ⟨i, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 hm
              exact y.2.2 (mem_iUnion.2 ⟨i, (t, w), hw,
                (hJF i t w ((show ‖w‖ < 1 from hw).le.trans one_le_two)).trans hFq⟩)
          exact hpre _ (hΩh ⟨q, hqo⟩ hq)
            ((hΦh ⟨q, hqo⟩ hq).trans (congrArg h' (Subtype.ext hFq)))
      · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
        exact hpre _ (hΩν i p) (hΦν i p (hνC i))
  have hbd : ∀ p, M.param p ∉ CM := fun p hp => by
    rw [hCM] at hp
    obtain ⟨q, hq, e'⟩ := hp
    have hb : M.param p ∈ manifoldBoundary 3 M.carrier := M.range_param ▸ mem_range_self p
    exact (heI (hCE hq)) (e' ▸ hb)
  have hjpar : ∀ p, jN (N.param p) = Φ (j (M.param p)) := fun p => by
    rw [← hparam p, hjφ _ (hbd p)]
  have : CompactSpace N.carrier := N.compactSpace
  have : T2Space B'.carrier := B'.isTopologicalManifold.2.1
  have hdug : B.dugFace true ⊆ Ω ∧ Φ '' B.dugFace true = B'.dugFace true := by
    constructor
    · rintro b (⟨⟨q, -, rfl⟩, -⟩ | hb)
      · exact (hΦpar q).1
      · obtain ⟨a, -, p, -, rfl⟩ := mem_iUnion₂.1 hb
        exact (hΦtube a p).1
    · simp only [BottomTopTangle.dugFace, image_union, image_iUnion, image_image, hΦtube]
      refine congrArg (· ∪ _) (Subset.antisymm ?_ ?_)
      · rintro _ ⟨_, ⟨⟨q, hq, rfl⟩, hb⟩, rfl⟩
        exact ⟨⟨q, hq, (hΦpar q).2.symm⟩, (hΦext _ (hΦpar q).1).1 hb⟩
      · rintro _ ⟨⟨q, hq, rfl⟩, hb⟩
        exact ⟨_, ⟨⟨q, hq, rfl⟩, (hΦext _ (hΦpar q).1).2 ((hΦpar q).2.symm ▸ hb)⟩,
          (hΦpar q).2⟩
  refine ⟨N, ⟨hκM, hoffM, φ, η, ⟨hφ, hη, hηout, hNall, hNglue⟩, hparam⟩, ⟨jN, hjc⟩,
    (hjc.isClosedEmbedding hji).isEmbedding, hjrange, fun p => ?_, fun q q' hq => ?_,
    fun i t θ q hq => ?_, ?_, ?_⟩
  · exact (hjpar _).trans ((congrArg Φ (hside p)).trans (hΦpar _).2)
  · exact (hjpar _).trans ((congrArg Φ (hbot q q' hq)).trans (hΦpar _).2)
  · exact (hjpar _).trans ((congrArg Φ (hhandle i t θ q hq)).trans (hΦtube _ _).2)
  · rw [show ((⟨jN, hjc⟩ : C(N.carrier, B'.carrier)).comp N.top : standardSurface g → _) =
      Φ ∘ (j.comp M.top) from funext fun q => hjpar _, range_comp, htop, hdug.2]
  · intro i
    have hwithin : ∀ {x : B.carrier} {x' : B'.carrier} {γ δ : unitInterval → B.carrier}
        {γ' δ' : unitInterval → B'.carrier}, HomotopicWithin (B.dugFace true) x γ δ → Φ x = x' →
        (∀ s, Φ (γ s) = γ' s) → (∀ s, Φ (δ s) = δ' s) →
          HomotopicWithin (B'.dugFace true) x' γ' δ' := by
      rintro x x' γ δ γ' δ' ⟨H, h1, h2, hx, hmem⟩ rfl hγ hδ
      refine ⟨⟨Φ ∘ H, hΦc.comp_continuous H.continuous fun p => hdug.1 (hmem p)⟩,
        fun s => ?_, fun s => ?_, fun t => ⟨congrArg Φ (hx t).1, congrArg Φ (hx t).2⟩,
        fun p => hdug.2.subset (mem_image_of_mem _ (hmem p))⟩
      · exact (congrArg Φ (h1 s)).trans (hγ s)
      · exact (congrArg Φ (h2 s)).trans (hδ s)
    have hpath : ∀ a, (∀ s, Φ (B.longitude a s) = B'.longitude a s) ∧
        ∀ s, Φ (B.meridian a s) = B'.meridian a s := fun a => by
      constructor <;> intro s <;>
        simp only [BottomTopTangle.longitude, BottomTopTangle.meridian, Path.trans_apply,
          Path.symm_apply, Function.comp_apply] <;>
        split_ifs <;> first | exact (hΦpar _).2 | exact (hΦtube _ _).2
    exact ⟨hwithin (hloop i).1 (hΦpar _).2 (fun s => (hjpar _).symm) (hpath _).1,
      hwithin (hloop i).2 (hΦpar _).2 (fun s => (hjpar _).symm) (hpath _).2⟩

end FiniteTypeFoundations

end
