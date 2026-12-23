import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveGlue
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveValue
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry

/-!
# Moves on unions of faces

Smooth moves on some faces of an extended simplex, with the same graphs on common faces, are one
move on the union of the faces: a move is determined on the doubles by its graph, so the moves
pulled back to the hyperplanes agree where two of them meet.  Every extension of such a move has
smooth images along the maps into these faces, as is asked for smoothing it relative to them.

## Main results

* `IsMove.eqOn_of_moveGraph`: a move is determined on the doubles by its graph.
* `IsSmoothMove.isImageSmoothAlong`: extensions of a smooth move on a face have smooth images
  along the maps into the face.
* `exists_isMove_faces`: the move on a union of faces.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l N : ℕ} {X : StructuredSingularityDatum n (k + 1)}
  {u : ExtSimplex l → X.topBundle.Base} {C : Set (ExtSimplex l)}
  {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}

/-- A move depends only on the labels of its parameters. -/
theorem IsMove.congr_labels (h : IsMove X u C N σ) {u' : ExtSimplex l → X.topBundle.Base}
    (he : EqOn u' u C) : IsMove X u' C N σ where
  le := h.le
  smooth j s₀ hs₀ := by
    obtain ⟨U, hU, hsU, M, Ψ, hkM, hΨ, hr⟩ := h.smooth j s₀ hs₀
    exact ⟨U, hU, hsU, M, Ψ, hkM, hΨ, fun s hs ↦ by rw [he hs.2]; exact hr s hs⟩
  injOn j s hs := by rw [he hs]; exact h.injOn j s hs
  support j s hs := by rw [he hs]; exact h.support j s hs
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded
    exact ⟨R, fun j s hs ↦ by rw [he hs]; exact hR j s hs⟩
  flip j s hs := by rw [he hs]; exact h.flip j s hs
  sign j s hs := by rw [he hs]; exact h.sign j s hs
  bands := by
    obtain ⟨ε, hc, hp, hb⟩ := h.bands
    exact ⟨ε, hc, hp, fun s hs ↦ by rw [he hs]; exact hb s hs⟩

/-- A move is determined on the doubles by its graph: at parameters with one label two moves
with the same graph are equal there. -/
theorem IsMove.eqOn_of_moveGraph {l' N' : ℕ} {v : ExtSimplex l' → X.topBundle.Base}
    {C' : Set (ExtSimplex l')} {σ' : Fin (k + 1) → ExtSimplex l' → (ℕ → ℝ) → ℕ → ℝ}
    {s : ExtSimplex l} {s' : ExtSimplex l'} {j : Fin (k + 1)}
    (h : IsMove X u C N σ) (h' : IsMove X v C' N' σ') (hs : s ∈ C) (hs' : s' ∈ C')
    (huv : v s' = u s)
    (hg : ∀ q y, ((s, q), y) ∈ moveGraph X u N σ j → ((s', q), y) ∈ moveGraph X v N' σ' j) :
    EqOn (σ j s) (σ' j s') (doublePoints X j (u s)) := by
  suffices H : ∀ m, ∀ e ∈ doublePoints X j (u s), (∀ p, m ≤ p → p < k - (j : ℕ) → 0 ≤ e p) →
      σ j s e = σ' j s' e from fun e he ↦ H (k - (j : ℕ)) e he fun p hp hp' ↦
    absurd hp' hp.not_gt
  intro m
  induction m with
  | zero =>
    intro e he hpos
    obtain ⟨M, Ψ, hw⟩ := h.exists_moveAt hs
    obtain ⟨M', Ψ', hw'⟩ := h'.exists_moveAt hs'
    obtain ⟨f, rfl⟩ := hw.exists_eq j e he
    obtain ⟨f', v', hq, hd', -, -, hy⟩ := hw'.mem_moveGraph_iff.1
      (hg _ _ (hw.mem_moveGraph_iff.2
        ⟨f, 0, rfl, he, fun p hp ↦ hpos p (Nat.zero_le p) hp, zero_mem _, rfl⟩))
    rw [hw.eq j f he, (Prod.mk.inj hy).1, (Prod.mk.inj hq).1, hw'.eq j f' hd']
  | succ m ih =>
    intro e he hpos
    by_cases hm : m < k - (j : ℕ) ∧ e m < 0
    · set e' := Function.update e m (-(e m)) with he'_def
      have he' : e' ∈ doublePoints X j (u s) := update_neg_mem_doublePoints X hm.1 he
      have heq : σ j s e' = σ' j s' e' := ih e' he' fun p hp hp' ↦ by
        rcases eq_or_lt_of_le hp with rfl | hlt
        · rw [he'_def, Function.update_self]
          exact neg_nonneg.2 hm.2.le
        · rw [he'_def, Function.update_of_ne hlt.ne']
          exact hpos p hlt hp'
      have hback : Function.update e' m (-(e' m)) = e := by simp [e']
      rw [← hback, h.flip j s hs e' he' m hm.1, h'.flip j s' hs' e' (huv ▸ he') m hm.1, heq]
    · refine ih e he fun p hp hp' ↦ ?_
      rcases eq_or_lt_of_le hp with rfl | hlt
      · exact not_lt.1 fun hneg ↦ hm ⟨hp', hneg⟩
      · exact hpos p hlt hp'

/-- The graph of a move depends only on its values on the doubles, in any larger space. -/
theorem IsMove.moveGraph_eq (h : IsMove X u univ N σ) {N' : ℕ} (hN : N ≤ N')
    {σ' : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}
    (he : ∀ j s, EqOn (σ' j s) (σ j s) (doublePoints X j (u s))) :
    moveGraph X u N' σ' = moveGraph X u N σ := by
  have h' : IsMove X u univ N' σ' := (h.mono_dim hN).congr fun j s _ ↦ he j s
  funext j
  refine Set.ext fun ⟨⟨s, q⟩, y⟩ ↦ ?_
  have hinc : ∀ y, ((s, q), y) ∈ moveGraph X u N σ j → ((s, q), y) ∈ moveGraph X u N' σ' j := by
    intro y hy
    obtain ⟨M, Ψ, hw⟩ := h.exists_moveAt (mem_univ s)
    have hq := hy.1
    obtain ⟨e, v, rfl, -, -, -, rfl⟩ := hw.mem_moveGraph_iff.1 hy
    refine ⟨hq, M, fun f ↦ padTo N N' (Ψ j f), e, v, (padTo N N').contDiff.comp (hw.smooth j),
      hw.exists_eq j, fun f hf ↦ ?_, rfl, Prod.ext (extendZero_padTo_of_le hN _).symm ?_⟩
    · exact ((he j s hf).trans (hw.eq j f hf)).trans (extendZero_padTo_of_le hN _).symm
    · have hd : HasFDerivAt (fun f ↦ padTo N N' (Ψ j f))
          ((padTo N N').comp (fderiv ℝ (Ψ j) e)) e :=
        (padTo N N').hasFDerivAt.comp e ((hw.smooth j).differentiable (by simp) e).hasFDerivAt
      rw [hd.fderiv]
      exact (extendZero_padTo_of_le hN _).symm
  refine ⟨fun hy ↦ ?_, hinc y⟩
  obtain ⟨y₀, hy₀, -⟩ := h.existsUnique_image (mem_univ s) hy.1
  rwa [(h'.existsUnique_image (mem_univ s) hy.1).unique hy (hinc _ hy₀)]

/-- A smooth family in more coordinates, along a smooth map of parameters, is a smooth family. -/
theorem isSmoothFamilyOn_padTo {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {r R d : ℕ} (hrR : r ≤ R)
    {S : Set ((Fin r → ℝ) × V)} (hS : IsSmoothFamilyOn d S univ) {φ : V' → V}
    (hφ : ContDiff ℝ ∞ φ) :
    IsSmoothFamilyOn d {q : (Fin R → ℝ) × V' | ∃ y, (y, φ q.2) ∈ S ∧ q.1 = padTo r R y} univ := by
  rintro ⟨_, t⟩ ⟨y, hy, rfl⟩ -
  obtain ⟨c, f, W, hW, hyW, hc, hf, hsurj, hfW⟩ := hS (y, φ t) hy trivial
  -- the coordinates outside the smaller space
  let tail : (Fin R → ℝ) →L[ℝ] (Fin (R - r) → ℝ) := ContinuousLinearMap.pi fun i : Fin (R - r) ↦
    ContinuousLinearMap.proj ⟨r + (i : ℕ), by omega⟩
  let join : (Fin c → ℝ) × (Fin (R - r) → ℝ) →L[ℝ] (Fin (c + (R - r)) → ℝ) :=
    ContinuousLinearMap.pi (Fin.addCases
      (fun a ↦ (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℝ _ _))
      fun b ↦ (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))
  have hjoin : ∀ (x : (Fin c → ℝ) × (Fin (R - r) → ℝ)), join x = Fin.append x.1 x.2 := fun x ↦
    funext (Fin.addCases (fun a ↦ by simp [join]) fun b ↦ by simp [join])
  let ψ : (Fin R → ℝ) × V' → (Fin r → ℝ) × V := fun q ↦ (padTo R r q.1, φ q.2)
  have hψ : ContDiff ℝ ∞ ψ :=
    ((padTo R r).contDiff.comp contDiff_fst).prodMk (hφ.comp contDiff_snd)
  have hψp : ψ (padTo r R y, t) = (y, φ t) := Prod.ext (padTo_padTo hrR y) rfl
  refine ⟨c + (R - r), fun q ↦ join (f (ψ q), tail q.1), ψ ⁻¹' W, hW.preimage hψ.continuous,
    show ψ (padTo r R y, t) ∈ W from hψp ▸ hyW, ?_,
    join.contDiff.comp_contDiffOn ((hf.comp hψ.contDiffOn fun _ h ↦ h).prodMk
      (tail.contDiff.comp contDiff_fst).contDiffOn), fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · simp only [Module.finrank_fin_fun] at hc ⊢
    omega
  · have hd₀ : HasFDerivAt (fun x ↦ f (x, φ q.2)) (fibreDeriv f (ψ q)) (padTo R r q.1) :=
      (isSmoothAlongFibres_of_contDiffOn hW hf).hasFDerivAt (q := ψ q) hq
    have hd : HasFDerivAt (fun e ↦ join (f (padTo R r e, φ q.2), tail e))
        (join.comp (((fibreDeriv f (ψ q)).comp (padTo R r)).prod tail)) q.1 :=
      join.hasFDerivAt.comp q.1
        ((hd₀.comp q.1 (padTo R r).hasFDerivAt).prodMk tail.hasFDerivAt)
    rw [show fibreDeriv (fun q ↦ join (f (ψ q), tail q.1)) q = _ from hd.fderiv]
    intro z
    obtain ⟨w, hw⟩ := hsurj (ψ q) hq fun a ↦ z (Fin.castAdd _ a)
    let e : Fin R → ℝ := fun p ↦
      if h : (p : ℕ) < r then w ⟨p, h⟩ else z (Fin.natAdd c ⟨(p : ℕ) - r, by omega⟩)
    have he : padTo R r e = w := funext fun p ↦ by
      simp [padTo_apply, extendZero, e, p.isLt, p.isLt.trans_le hrR]
    have het : tail e = fun b ↦ z (Fin.natAdd c b) := funext fun b ↦ by simp [tail, e]; rfl
    refine ⟨e, ?_⟩
    show join (fibreDeriv f (ψ q) (padTo R r e), tail e) = z
    rw [hjoin, he, hw, het]
    exact Fin.append_castAdd_natAdd
  · constructor
    · rintro ⟨z, hz, hqz⟩
      have h1 : f (ψ q) = 0 := (hfW _ hq).1 (by simpa [ψ, hqz, padTo_padTo hrR] using hz)
      have h2 : tail q.1 = 0 := funext fun b ↦ by
        simp [tail, hqz, padTo_apply, extendZero]
      show join (f (ψ q), tail q.1) = 0
      rw [h1, h2]
      exact map_zero join
    · intro h0
      simp only [hjoin] at h0
      refine ⟨padTo R r q.1, (hfW _ hq).2 (funext fun a ↦ ?_), funext fun p ↦ ?_⟩
      · simpa using congrFun h0 (Fin.castAdd _ a)
      · rw [padTo_apply]
        unfold extendZero
        split_ifs with hp
        · simp [padTo_apply, extendZero, p.isLt]
        · have h1 := congrFun h0 (Fin.natAdd c ⟨(p : ℕ) - r, by omega⟩)
          simp only [Fin.append_right, Pi.zero_apply] at h1
          have h2 : (⟨r + ((p : ℕ) - r), by omega⟩ : Fin R) = p := Fin.ext (by simp; omega)
          rw [← h1]
          exact (congrArg q.1 h2).symm

/-- Any map equal on the doubles over a face to a smooth move on it, in any larger space, has
smooth images along the smooth maps into the face. -/
theorem IsSmoothMove.isImageSmoothAlong {a : Fin (l + 2)}
    (h : IsSmoothMove X u N σ) {v : ExtSimplex (l + 1) → X.topBundle.Base} {N' : ℕ}
    {σ' : Fin (k + 1) → ExtSimplex (l + 1) → (ℕ → ℝ) → ℕ → ℝ} (hN : N ≤ N')
    (hv : ∀ s, v (ExtSimplex.map a.succAbove s) = u s)
    (hσ : ∀ j s, EqOn (σ' j (ExtSimplex.map a.succAbove s)) (σ j s) (doublePoints X j (u s)))
    {γ : (Fin (l + 1) → ℝ) → ExtSimplex (l + 1)} (hγ : ContDiff ℝ ∞ fun w ↦ (γ w).1)
    (hγa : ∀ w, (γ w).1 a = 0) : IsImageSmoothAlong X v N' σ' γ := by
  intro j
  let φ : (Fin (l + 1) → ℝ) → Fin l → ℝ :=
    fun w ↦ ExtSimplex.chart l (ExtSimplex.faceProj a (γ w))
  have hφ : ContDiff ℝ ∞ φ := contDiff_pi.2 fun i ↦ by
    show ContDiff ℝ ∞ fun w ↦ (ExtSimplex.map (Function.invFun a.succAbove) (γ w)).1 i.succ
    simp only [ExtSimplex.map_val, ExtSimplex.pushforward_apply]
    exact ContDiff.sum fun p _ ↦ (contDiff_apply ℝ ℝ p).comp hγ
  have key : (fun x : (Fin N' → ℝ) × (Fin (l + 1) → ℝ) ↦
      (x.1, ExtSimplex.chart (l + 1) (γ x.2))) ⁻¹' moveImage X v N' σ' j =
      {q | ∃ y, (y, φ q.2) ∈ moveImage X u N σ j ∧ q.1 = padTo N N' y} := by
    ext ⟨x, w⟩
    simp only [moveImage, mem_preimage, mem_ofPred_eq, φ, Homeomorph.symm_apply_apply]
    set s := ExtSimplex.faceProj a (γ w) with hs
    rw [← ExtSimplex.map_faceProj a (γ w) (hγa w), ← hs, hv]
    constructor
    · rintro ⟨e, he, hx⟩
      rw [hσ j s he] at hx
      have h0 : extendZero N (padTo N' N x) = extendZero N' x := extendZero_padTo fun p hp ↦
        (congrFun hx p).symm.trans (h.support j s trivial e he p (Or.inr hp))
      exact ⟨padTo N' N x, ⟨e, he, hx.trans h0.symm⟩, extendZero_injective N'
        (h0.symm.trans (extendZero_padTo_of_le hN _).symm)⟩
    · rintro ⟨y, ⟨e, he, hy⟩, rfl⟩
      exact ⟨e, he, (hσ j s he).trans (hy.trans (extendZero_padTo_of_le hN y).symm)⟩
  rw [key]
  exact isSmoothFamilyOn_padTo hN (h.image_smooth j) hφ

/-- **Moves on unions of faces.**  Smooth moves on faces with the same graphs on the common faces
are one move on the union of the faces, with their values on the doubles and their graphs. -/
theorem exists_isMove_faces {u : ExtSimplex (l + 1) → X.topBundle.Base} (hu : Continuous u)
    (hA : HasBandedDoubles X u) (F : Finset (Fin (l + 2))) (N : Fin (l + 2) → ℕ)
    (σ : Fin (l + 2) → Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ)
    (h : ∀ a ∈ F, IsSmoothMove X (u ∘ ExtSimplex.map a.succAbove) (N a) (σ a))
    (hcompat : ∀ a ∈ F, ∀ b ∈ F, ∀ (m : ℕ) (f g : Fin (m + 1) → Fin (l + 1)),
      a.succAbove ∘ f = b.succAbove ∘ g →
        (moveGraph X (u ∘ ExtSimplex.map a.succAbove) (N a) (σ a)).spatial f =
          (moveGraph X (u ∘ ExtSimplex.map b.succAbove) (N b) (σ b)).spatial g) :
    ∃ N' σ', IsMove X u {s | ∃ a ∈ F, s.1 a = 0} N' σ' ∧ (∀ a ∈ F, N a ≤ N') ∧
      (∀ a ∈ F, ∀ j s, EqOn (σ' j (ExtSimplex.map a.succAbove s)) (σ a j s)
        (doublePoints X j (u (ExtSimplex.map a.succAbove s)))) ∧
      ∀ a ∈ F, (moveGraph X u N' σ').spatial a.succAbove =
        moveGraph X (u ∘ ExtSimplex.map a.succAbove) (N a) (σ a) := by
  classical
  let proj : Fin (l + 2) → C(ExtSimplex (l + 1), ExtSimplex l) := fun a ↦
    ⟨ExtSimplex.faceProj a, ExtSimplex.continuous_faceProj a⟩
  let C : {a // a ∈ F} → Set (ExtSimplex (l + 1)) := fun c ↦ {s | s.1 c.1 = 0}
  have hC : ∀ c, IsClosed (C c) := fun c ↦
    isClosed_eq ((continuous_apply c.1).comp continuous_subtype_val) continuous_const
  have hface : ∀ a (s : ExtSimplex (l + 1)), s.1 a = 0 →
      u (ExtSimplex.map a.succAbove (ExtSimplex.faceProj a s)) = u s := fun a s hs ↦ by
    rw [ExtSimplex.map_faceProj a s hs]
  have hpiece : ∀ c : {a // a ∈ F},
      IsMove X u (C c) (N c) fun j s ↦ σ c j (ExtSimplex.faceProj c.1 s) := fun c ↦
    (((h c c.2).toIsMove.comp (proj c)).mono (subset_univ _)).congr_labels
      fun s hs ↦ (hface c.1 s hs).symm
  have hagree : ∀ (c c' : {a // a ∈ F}) j, ∀ s ∈ C c ∩ C c',
      EqOn (σ c j (ExtSimplex.faceProj c.1 s)) (σ c' j (ExtSimplex.faceProj c'.1 s))
        (doublePoints X j (u s)) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ j s ⟨hsa, hsb⟩
    dsimp only
    replace hsa : s.1 a = 0 := hsa
    replace hsb : s.1 b = 0 := hsb
    by_cases hab : a = b
    · rw [hab]
      exact fun _ _ ↦ rfl
    -- a point of both faces comes from their common face
    obtain ⟨c, -, hc⟩ : ∃ c ∈ Finset.univ, s.1 c ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [s.2]; exact one_ne_zero)
    have hca : c ≠ a := fun e ↦ hc (e ▸ hsa)
    have hcb : c ≠ b := fun e ↦ hc (e ▸ hsb)
    let ρ : Fin (l + 2) → Fin (l + 2) := Function.update id b c
    let f : Fin (l + 1) → Fin (l + 1) := fun i ↦ Function.invFun a.succAbove (ρ (a.succAbove i))
    let g : Fin (l + 1) → Fin (l + 1) := fun i ↦ Function.invFun b.succAbove (ρ (a.succAbove i))
    have hρa : ∀ i, ρ (a.succAbove i) ≠ a := fun i ↦ by
      by_cases hi : a.succAbove i = b
      · simp [ρ, hi, hca]
      · simp [ρ, hi, Fin.succAbove_ne a i]
    have hρb : ∀ i, ρ (a.succAbove i) ≠ b := fun i ↦ by
      by_cases hi : a.succAbove i = b
      · simp [ρ, hi, hcb]
      · simp [ρ, hi]
    have hf : a.succAbove ∘ f = ρ ∘ a.succAbove :=
      funext fun i ↦ Function.invFun_eq (Fin.exists_succAbove_eq (hρa i))
    have hg : b.succAbove ∘ g = ρ ∘ a.succAbove :=
      funext fun i ↦ Function.invFun_eq (Fin.exists_succAbove_eq (hρb i))
    set z := ExtSimplex.faceProj a s
    have hz : ExtSimplex.map (ρ ∘ a.succAbove) z = s := by
      rw [ExtSimplex.map_comp, ExtSimplex.map_faceProj a s hsa]
      apply ExtSimplex.ext
      rw [ExtSimplex.map_val]
      refine ExtSimplex.pushforward_eq_self fun p hp ↦ ?_
      have hpb : p ≠ b := fun e ↦ hp (e ▸ hsb)
      simp [ρ, hpb]
    have hza : ExtSimplex.map f z = z := by
      conv_lhs =>
        rw [← ExtSimplex.faceProj_map a (ExtSimplex.map f z), ← ExtSimplex.map_comp, hf, hz]
    have hzb : ExtSimplex.map g z = ExtSimplex.faceProj b s := by
      rw [← ExtSimplex.faceProj_map b (ExtSimplex.map g z), ← ExtSimplex.map_comp, hg, hz]
    have hg' := congrFun (hcompat a ha b hb l f g (hf.trans hg.symm)) j
    rw [← hface a s hsa]
    refine (h a ha).toIsMove.eqOn_of_moveGraph (h b hb).toIsMove (mem_univ _) (mem_univ _)
      ((hface b s hsb).trans (hface a s hsa).symm) fun q y hy ↦ ?_
    have hy' : ((z, q), y) ∈
        (moveGraph X (u ∘ ExtSimplex.map a.succAbove) (N a) (σ a)).spatial f j :=
      show ((ExtSimplex.map f z, q), y) ∈ _ by rwa [hza]
    rw [hg'] at hy'
    rwa [← hzb]
  obtain ⟨N₀, σ', hσ', heq⟩ := exists_isMove_iUnion hu hA hC hpiece hagree
  refine ⟨max N₀ (F.sup N), σ', ?_, fun a ha ↦ (Finset.le_sup ha).trans (le_max_right _ _),
    ?_, fun a ha ↦ ?_⟩
  · refine (hσ'.mono_dim (le_max_left _ _)).mono fun s hs ↦ ?_
    obtain ⟨a, ha, hs⟩ := hs
    exact mem_iUnion.2 ⟨⟨a, ha⟩, hs⟩
  · intro a ha j s e he
    refine (heq ⟨a, ha⟩ j _ (ExtSimplex.map_succAbove_val_self a s) he).trans ?_
    show σ a j (ExtSimplex.faceProj a _) e = σ a j s e
    rw [ExtSimplex.faceProj_map]
  · rw [← moveGraph_spatial]
    refine (h a ha).toIsMove.moveGraph_eq ((Finset.le_sup ha).trans (le_max_right _ _))
      fun j s e he ↦ (heq ⟨a, ha⟩ j _ (ExtSimplex.map_succAbove_val_self a s) he).trans ?_
    show σ a j (ExtSimplex.faceProj a _) e = σ a j s e
    rw [ExtSimplex.faceProj_map]

end CobordismSingularities.StrataSmoothing
