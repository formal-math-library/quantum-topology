/-
Surgery on a clasper in a cobordism as a filling by an untwisted germ.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.ToTree
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.GermUnique
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineModel
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineTwist
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.StrandTurn
import Canon.Lemmas.FiniteTypeFoundations.Topology.PieceCarries

/-!
# Surgeries as fillings

A surgery of degree `k` is surgery along a tree clasper, whose line model puts it in space off
lines in the cobordism, where the surgery is a filling by a germ of a tangle congruent to the
straight one.  With enough parallel axes one axis of every leaf has only untwisted lines; the
embedding extends across all other lines, and there the twist is absorbed in the germ.

## Main results

* `FiniteTypeFoundations.Slots.exists_filling_lineModel`.
-/

open Set Metric Function Filter Topology TopManifold AlgebraicTopology Clasper
open FiniteTypeFoundations.LocalDegree
open Canon (SlabTangle)
open Canon.SlabTangle (straight)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {g f m : ℕ}

/-- Turns along a line do not see a change which keeps away from it. -/
theorem Turns.of_eq_beside {G : Space → Circle} {h h' : Space → Space} {i j : Fin m} {a : ℤ}
    (hij : i ≠ j) (he : ∀ v, 1 ≤ ‖lineCoord i v‖ → h' v = h v) (ht : Turns (G ∘ h) j a) :
    Turns (G ∘ h') j a := by
  filter_upwards [ht] with R hR
  filter_upwards [hR] with δ ⟨c, hc, hd⟩
  refine ⟨c, fun z => ?_, hd⟩
  rw [hc, comp_apply, comp_apply, he]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  have h1 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (i : ℕ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (by
      exact_mod_cast Fin.val_ne_iff.2 (Ne.symm hij)) : ((j : ℤ) - (i : ℤ)) ≠ 0)
  simpa [lineCoord, pushedSquare] using h1

/-- Lines across which the embedding extends are untwisted one after another. -/
theorem exists_turns_zero {M N : Cobordism g f} {E : Space → M.carrier} {γ : SlabTangle m 0}
    {G : Fin m → Space → Circle}
    (hG : ∀ i, ContinuousOn (G i) (range (γ.toFun i))ᶜ) (hμ : ∀ i, Winds (G i) i (-1))
    (S : Finset (Fin m)) {h : Space → Space} {U : Set Space} (hh : IsLineGerm γ h U)
    (hN : IsFilling M E m h U N)
    (hEc : ∀ i ∈ S, ContinuousOn E ((lineTubes m 0)ᶜ ∪ {v | lineCoord i v = 0}))
    (hEi : ∀ i ∈ S, InjOn E ((lineTubes m 0)ᶜ ∪ {v | lineCoord i v = 0}))
    (h0 : ∀ i ∉ S, Turns (G i ∘ h) i 0) :
    ∃ (h' : Space → Space) (U' : Set Space), IsLineGerm γ h' U' ∧ IsFilling M E m h' U' N ∧
      ∀ i, Turns (G i ∘ h') i 0 := by
  classical
  induction S using Finset.induction_on generalizing h U with
  | empty => exact ⟨h, U, hh, hN, fun i => h0 i (Finset.notMem_empty i)⟩
  | @insert i S hi ih =>
    obtain ⟨h', U', hh', hN', ht, -, he⟩ := hN.exists_twist hh i
      (hEc i (Finset.mem_insert_self i S)) (hEi i (Finset.mem_insert_self i S))
      ((hG i).mono (compl_subset_compl.2 (hh.image_lineTubes.symm ▸
        subset_iUnion (fun i => range (γ.toFun i)) i)))
      (hμ i)
    refine ih hh' hN' (fun l hl => hEc l (Finset.mem_insert_of_mem hl))
      (fun l hl => hEi l (Finset.mem_insert_of_mem hl)) fun l hl => ?_
    by_cases hli : l = i
    · exact hli ▸ ht
    · exact (h0 l (by simp [hli, hl])).of_eq_beside (Ne.symm hli) he

/-- The differential of a map of space which preserves the standard orientation has positive
determinant. -/
theorem det_pos_of_preservesAt {F : Space → Space} {x : Space}
    (h : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) F x) :
    0 < (fderiv ℝ F x).det := by
  obtain ⟨A, hA, hor⟩ := h
  let B : Space ≃ₗ[ℝ] Space := A
  have hB : (B : Space →ₗ[ℝ] Space) = (fderiv ℝ F x : Space →ₗ[ℝ] Space) :=
    LinearMap.ext fun v => (hA v).trans (by rw [mfderiv_eq_fderiv]; rfl)
  have hdet := (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff B B.finrank_eq _).1 hor
  rw [hB] at hdet
  exact hdet

/-- **A surgery is a filling.**  The result of a surgery of degree `k` is a filling by an
untwisted germ of a tangle congruent to the straight one modulo moves of weight `2 * (k + 1)`. -/
theorem exists_filling_lineModel {k : ℕ} (hk : 1 ≤ k) {M N : Cobordism g f}
    (hN : M.IsYkSurgery k N) :
    ∃ (m : ℕ) (E : Space → M.carrier) (h : Space → Space) (U : Set Space) (X : SlabTangle m 0),
      IsLineEmbedding M E m ∧ IsLineGerm X h U ∧ IsUntwisted m h U ∧ IsFilling M E m h U N ∧
        X.IsCongruent (2 * (k + 1)) (straight m 0) := by
  classical
  obtain ⟨P, G, hc, ha, hn, ht, U₀, κ, hκ, hNs⟩ := hN.exists_tree hk
  have := M.isTopologicalManifold.t2Space
  obtain ⟨m, c, E, θ, ν, F, C, X, hEd, hEi, hθ, hex, hC, hCs, hFC, himg, hX⟩ :=
    exists_lineModel hc ha ht hκ (2 * G.numEdges + 1)
  rw [hn] at hX
  obtain ⟨hF1, hF2, hF3, hν1, -, hν2, hν3, hν4, hν5⟩ := id hex
  set L := GraphClasper.tubeCores θ with hLdef
  let D : (Fin G.numLeaves → Fin (2 * G.numEdges + 1)) → Set Space :=
    fun s => {v | ∀ i, (c i).2 = s (c i).1 → lineCoord i v ≠ 0}
  have hD : ∀ s, IsOpen (D s) := fun s => by
    simp only [D, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_ne_fun (continuous_lineCoord i) continuous_const
  have hlD : ∀ s, (lineTubes m 0)ᶜ ⊆ D s :=
    fun s v hv i _ e => hv ⟨i, norm_le_zero_iff.2 e⟩
  have hEc : ∀ s, ContinuousOn (E s) (D s) := fun s v hv =>
    (hEd s v hv).1.continuousAt.continuousWithinAt
  -- the solid tori in space
  let s₁ : Fin G.numLeaves → Fin (2 * G.numEdges + 1) := fun _ => 0
  have hL0 : IsOpen (lineTubes m 0)ᶜ := (isClosed_lineTubes 0).isOpen_compl
  have hemb₁ := (isOpenEmbedding_domRestrict M hL0
    (E := P.map ∘ E s₁) (P.isOrientedPiece.1.continuous.comp_continuousOn ((hEc s₁).mono (hlD s₁)))
    fun a ha b hb e => hEi s₁ (hlD s₁ ha) (hlD s₁ hb) (P.isOrientedPiece.1.injective e)).1
  obtain ⟨-, hκc, -, hκi⟩ := hκ.isFramedTubes
  have hball : (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 ⊆ univ ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono Subset.rfl ball_subset_closedBall
  have hθl : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, θ x q ∈ (lineTubes m 0)ᶜ :=
    fun x q hq => (hθ x q.1 q.2 (mem_ball_zero_iff.1 hq.2)).1
  have hθE : ∀ s x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, E s (θ x q) = κ x q :=
    fun s x q hq => (hθ x q.1 q.2 (mem_ball_zero_iff.1 hq.2)).2 s
  have hθc : ∀ x, ContinuousOn (θ x) ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) := fun x => by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_subtype_val.comp (g := Subtype.val)
      (f := fun q : ↥((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) =>
        (⟨θ x q, hθl x q q.2⟩ : ↥(lineTubes m 0)ᶜ))
      (hemb₁.isEmbedding.continuous_iff.2 ?_)
    refine (P.isOrientedPiece.1.continuous.comp
      ((hκc x).continuousOn.mono hball).domRestrict).congr fun q => ?_
    exact congrArg P.map (hθE s₁ x q q.2).symm
  have hθi : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, θ x q = θ x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) :=
    fun x x' q hq q' hq' => by
      rw [← hκi x x' q (hball hq) q' (hball hq'), ← hθE s₁ x q hq, ← hθE s₁ x' q' hq']
      exact ⟨congrArg _, fun e => hEi s₁ (hlD s₁ (hθl x q hq)) (hlD s₁ (hθl x' q' hq')) e⟩
  have hθo : IsOpenSolidTori θ := isOpenSolidTori_of_injective
    (fun p => ⟨(chartAt _ p).trans (EuclideanHalfSpace.expChart 3), by simp⟩) hθc hθi
  have hLc : IsCompact L := hθo.isCompact_tubeCores
  have hLo : IsOpen Lᶜ := hLc.isClosed.isOpen_compl
  -- the untwisted lines
  obtain ⟨R, hR, hCR, hXR, hLR, ε, hε, hεR, hoff, s, hs, hlk⟩ :=
    exists_untwistedLines (w := 2 * (k + 1)) (by omega) hX hθc hθi
      (fun x t v hv => (hθ x t v hv).1) hF1.continuousOn hF2 hC hCs hFC himg
  have hpig : ∀ l, ∃ a : Fin (2 * G.numEdges + 1), ∀ i ∈ s, c i ≠ (l, a) := fun l => by
    by_contra hcon
    push Not at hcon
    have := (Finset.card_le_card (fun a _ => by
      obtain ⟨i, hi, e⟩ := hcon a
      exact Finset.mem_image.2 ⟨i, hi, by rw [e]⟩ :
        (Finset.univ : Finset (Fin (2 * G.numEdges + 1))) ⊆
        s.image fun i => (c i).2)).trans Finset.card_image_le
    simp [Fintype.card_bool] at this hs
    omega
  choose s₀ hs₀ using hpig
  have hchosen : ∀ i, (c i).2 = s₀ (c i).1 → i ∉ s := fun i hi hm =>
    hs₀ _ i hm (Prod.ext rfl hi)
  -- the embedding
  set E₀ := P.map ∘ E s₀ with hE₀
  have hE₀c : ContinuousOn E₀ (D s₀) := P.isOrientedPiece.1.continuous.comp_continuousOn (hEc s₀)
  have hE₀i : InjOn E₀ (D s₀) := fun a ha b hb e =>
    hEi s₀ ha hb (P.isOrientedPiece.1.injective e)
  have hE : IsLineEmbedding M E₀ m := by
    refine ⟨hE₀c.mono (hlD s₀), hE₀i.mono (hlD s₀), fun v hv => ?_, fun v hv => ?_⟩
    · exact (P.isOrientedPiece.2 (E s₀ v)).2.1
    · exact P.isOrientedPiece.carries_comp (hD s₀) (hlD s₀ hv) (hEc s₀) (hEi s₀)
        ((hEd s₀ v (hlD s₀ hv)).1.mdifferentiableAt (by simp)) (hEd s₀ v (hlD s₀ hv)).2
  -- the first germ and the first filling
  have hline : ∀ (i : Fin m) v, lineCoord i v = 0 → v ∉ L := fun i v hv hm => by
    obtain ⟨x, t, rfl⟩ := mem_iUnion.1 hm
    exact (hθ x t 0 (by simp)).1 ⟨i, norm_le_zero_iff.2 hv⟩
  have hlL : lineTubes m 0 ⊆ Lᶜ := fun v ⟨i, hi⟩ => hline i v (norm_le_zero_iff.1 hi)
  have hfpt := image_line hCs hFC himg
  have hdet : ∀ x ∈ Lᶜ, 0 < (fderiv ℝ F x).det := fun x hx => det_pos_of_preservesAt (hF3 x hx)
  have hg : IsLineGerm X F Lᶜ := by
    refine ⟨hLo, hlL, hF1.contDiffOn, hdet, hF2, ⟨C ∪ L, hC.union hLc,
      fun x hx hm => hx (.inr hm), fun x hx => hFC x fun hm => hx (.inl hm)⟩, fun i => ?_⟩
    have hp : ∀ t, (straight m 0).toFun i t = !₂[(i : ℝ) + 1, 0, t] := fun t => by simp
    ext y
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      rw [hp]
      by_cases hm : t ∈ Icc (0 : ℝ) 1
      · exact image_subset_range _ _ ((hfpt i t).1 hm)
      · exact ⟨t, ((hfpt i t).2 fun h => hm (Ioo_subset_Icc_self h)).symm⟩
    · rintro ⟨t, rfl⟩
      by_cases hm : t ∈ Icc (0 : ℝ) 1
      · exact image_mono (image_subset_range _ _) ((himg i).subset (mem_image_of_mem _ hm))
      · exact ⟨_, ⟨t, rfl⟩, (hp t).symm ▸ (hfpt i t).2 fun h => hm (Ioo_subset_Icc_self h)⟩
  have hreg : IsTopologicalRegluing θ F ν := by
    refine ⟨.of_continuous_injective_isOpenMap hF1.continuousOn.domRestrict hF2.injective
      fun V hV => ?_, isOpenSolidTori_of_injective
      (fun p => ⟨(chartAt _ p).trans (EuclideanHalfSpace.expChart 3), by simp⟩)
      (fun x => (hν1 x).continuousOn) hν2, hν3, hν4, hν5⟩
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
    rw [image_domRestrict]
    exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hO.inter hLo)
      (hF1.continuousOn.mono inter_subset_right) (hF2.mono inter_subset_right)
  have hfill : IsFilling M E₀ m F Lᶜ N := by
    obtain ⟨-, -, φ, ν', hregN, hφ⟩ := id hNs
    have hφo := Cobordism.preservesOn_regluing hκ.isFramedTubes hregN hφ
    have e : GraphClasper.tubeCores (fun x => E₀ ∘ θ x) =
        GraphClasper.tubeCores fun x => P.map ∘ κ x :=
      iUnion_congr fun x => congrArg range (funext fun t =>
        congrArg P.map (hθE s₀ x (t, 0) ⟨trivial, mem_ball_self one_pos⟩))
    have hregE : IsTopologicalRegluing (fun x => E₀ ∘ θ x) φ ν' := by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hregN
      refine ⟨e ▸ g1, g2, e ▸ g3, e ▸ g4, fun x t a r hr => ?_⟩
      rw [← g5 x t a r hr]
      exact congrArg φ (congrArg P.map (hθE s₀ x _ ⟨trivial, mem_ball_zero_iff.2 (by
        simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1] using hr.2)⟩))
    obtain ⟨E', hE'⟩ := (IsFillingVia.self (U := univ) hE (subset_univ _)).of_regluing
      (IsLineGerm.id_straight isOpen_univ (subset_univ _) (by simp)) hθo hreg
      (fun x q hq => by simpa using hθl x q hq) (fun p hp => hg.carries hp) (subset_univ _) hlL
      (fun v hv => hv) hregE hφ (e ▸ hφo)
    exact ⟨_, E', hE'⟩
  -- no line is twisted
  choose T hTc hTw hTs using exists_strandTurn (X := X) hR hXR
  have hfar : ∀ v : Space, R ≤ |v 1| ∨ R ≤ |v 2| → v ∉ L ∧ F v = v := fun v hv => by
    refine ⟨fun hm => ?_, hFC v fun hm => ?_⟩
    · rcases hv with h | h <;> linarith [(hLR v hm).1, (hLR v hm).2]
    · rcases hv with h | h
      · linarith [hCR v hm]
      · rw [abs_of_pos (hCs v hm).1] at h
        linarith [(hCs v hm).2]
  set S := Finset.univ.filter fun i => (c i).2 ≠ s₀ (c i).1 with hS
  have hext : ∀ i ∈ S, (lineTubes m 0)ᶜ ∪ {v | lineCoord i v = 0} ⊆ D s₀ := by
    rintro i hi v (hv | hv)
    · exact hlD s₀ hv
    · intro l hl e
      refine (Finset.mem_filter.1 hi).2 ?_
      have h1 : lineCoord i v = 0 := hv
      have h2 := congrArg Complex.re (h1.trans e.symm)
      simp [lineCoord] at h2
      rwa [show i = l from Fin.ext (by exact_mod_cast h2)]
  obtain ⟨h', U', hh', hN', h0⟩ := exists_turns_zero hTc hTw S hg hfill
    (fun i hi => hE₀c.mono (hext i hi)) (fun i hi => hE₀i.mono (hext i hi)) fun i hi =>
      turns_eq_zero_of_loopLinking hR hε hεR hXR hline hF1.continuousOn hF2 hfar hfpt himg
        (hTs i) (fun δ hδ z => (hoff δ hδ i z).2)
        (hlk i (hchosen i (by simpa [hS] using hi)))
  refine ⟨m, E₀, h', U', X, hE, hh', IsUntwisted.of_turns
    (hX.of_le (by omega : 4 ≤ 2 * (k + 1))) hh'
    fun i => ⟨T i, -1, by norm_num, (hTc i).mono (compl_subset_compl.2 ?_), hTw i, h0 i⟩, hN', hX⟩
  rw [hh'.image_lineTubes]
  exact subset_iUnion (fun i => range (X.toFun i)) i

end FiniteTypeFoundations.Slots

end
