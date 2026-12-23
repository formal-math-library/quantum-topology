import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingIntegral
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PartialIntegral
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeDiagram
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeKernel
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GlueJoin

/-!
# Joining kept pieces commutes with integrating

Joining pieces two at a time is gluing a series into their colours, which commutes with integrating
the other colours. Any joining is made of such steps.

## Main definitions and results

* `FiniteTypeFoundations.keptPieces S c`: joining on the left of a disjoint union only.
* `FiniteTypeFoundations.ofOpenSeries_joinPlainSeries_keptPieces`: it is `keptPairing`.
* `FiniteTypeFoundations.integral_joinPlainSeries`: joining commutes with integrating.
* `FiniteTypeFoundations.IntegratesTo.glue`: joining kept pieces keeps integrals.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix
open StrandChord (CompletedChordAlgebra)
open StrandChord.CompletedChordAlgebra (glue)

variable {C C' S : Type}

/-- The pieces that join those on the left along `c` and keep the components on the right. -/
def keptPieces (S : Type) (c : C' → List C) : C' ⊕ S → List (C ⊕ S) :=
  Sum.elim (fun x => (c x).map Sum.inl) fun s => [Sum.inr s]

/-- These pieces join intervals to intervals. -/
theorem isJoining_keptPieces {c : C' → List C}
    (hc : IsJoining (skeletonKinds fun _ : C => false) (skeletonKinds fun _ : C' => false) c) :
    IsJoining (skeletonKinds fun _ : C ⊕ S => false) (skeletonKinds fun _ : C' ⊕ S => false)
      (keptPieces S c) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩
  · rintro (x | s)
    · exact (hc.toIsCutting.nodup x).map Sum.inl_injective
    · exact List.nodup_singleton _
  · rintro (x | s) (x' | s') hne z hz hz'
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
      obtain ⟨t', ht', e⟩ := List.mem_map.mp hz'
      cases Sum.inl_injective e
      exact hc.toIsCutting.disjoint x x' (fun e => hne (congrArg Sum.inl e)) ht ht'
    · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hz
      simp [keptPieces] at hz'
    · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hz'
      simp [keptPieces] at hz
    · exact hne (congrArg Sum.inr (Sum.inr_injective
        ((List.mem_singleton.mp hz).symm.trans (List.mem_singleton.mp hz'))))
  · rintro (t | s)
    · obtain ⟨x, hx⟩ := hc.1.2.2 t
      exact ⟨Sum.inl x, List.mem_map.mpr ⟨t, hx, rfl⟩⟩
    · exact ⟨Sum.inr s, List.mem_singleton_self _⟩

/-- Joining twice on the left is joining once. -/
theorem composePieces_keptPieces {T : Type} (c₁ : C' → List T) (c₂ : T → List C) :
    composePieces (keptPieces S c₁) (keptPieces S c₂) =
      keptPieces S (composePieces c₁ c₂) := by
  funext x
  rcases x with x | s
  · simp [composePieces, keptPieces, List.flatMap_map, List.map_flatMap]
  · simp [composePieces, keptPieces]

/-- The series that joins joins no two pieces by a strut. -/
theorem kernelSeries_mem_substantial [Fintype C'] (c : C' → List C)
    (hlen : ∀ x, (∃ y, c x = [y]) ∨ ∃ a b, c x = [a, b]) :
    kernelSeries c ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
  refine Finset.prod_induction _ (fun z => z ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    (fun _ _ ha hb => JacobiSeries.mul_mem_substantial ha hb) (JacobiSeries.one_mem_substantial _)
    fun x _ => ?_
  rcases hlen x with ⟨y, h⟩ | ⟨a, b, h⟩ <;> rw [h, siteSeries]
  · exact JacobiSeries.exp_mem_substantial (JacobiSeries.ofHomogeneous_mem_substantial 1
      (DiagramSpace.strut_mem_substantialPart fun hxy => by simp at hxy))
  · refine JacobiSeries.recolour_mem_substantial _ ?_ CompositeKernel.bchOpen_mem_substantial
    rintro i ⟨m, hm⟩
    fin_cases i <;> simp [pieceColours] at hm ⊢

variable [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] [Fintype S] [DecidableEq S]

omit [Fintype C] [DecidableEq C] [DecidableEq C'] [DecidableEq S] in
/-- The series that joins on the left is the series that joins times renaming struts. -/
theorem kernelSeries_keptPieces (c : C' → List C)
    (hlen : ∀ x, (∃ y, c x = [y]) ∨ ∃ a b, c x = [a, b]) :
    kernelSeries (keptPieces S c) =
      JacobiSeries.recolour ℚ (Sum.map Sum.swap Sum.swap)
        (JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl)
            (JacobiSeries.linksSeries ℚ (id : S → S)) *
          JacobiSeries.recolour ℚ (Sum.map Sum.inr Sum.inr) (kernelSeries c)) := by
  rw [map_mul, CompositeKernel.linksSeries_eq_prod, kernelSeries, kernelSeries, map_prod,
    map_prod, map_prod, map_prod, Fintype.prod_sum_type, mul_comm]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun s _ => ?_)
    (Finset.prod_congr rfl fun x _ => ?_)
  · refine GradedCompletion.ext fun d => ?_
    simp only [keptPieces, Sum.elim_inr, siteSeries, JacobiSeries.recolour,
      GradedCompletion.component_map, GradedCompletion.component_exp_ofHomogeneous_one, map_smul,
      map_pow, DiagramSpace.recolour_strut, Sum.map_inl, Sum.map_inr, Sum.swap_inl, id_eq,
      DiagramSpace.strut_comm (Sum.inr (Sum.inr s : C ⊕ S))]
  · rcases hlen x with ⟨y, h⟩ | ⟨a, b, h⟩ <;>
      simp only [keptPieces, Sum.elim_inl, h, List.map_cons, List.map_nil, siteSeries]
    · refine GradedCompletion.ext fun d => ?_
      simp only [JacobiSeries.recolour, GradedCompletion.component_map,
        GradedCompletion.component_exp_ofHomogeneous_one, map_smul, map_pow,
        DiagramSpace.recolour_strut, Sum.map_inl, Sum.map_inr, Sum.swap_inr]
    · simp only [JacobiSeries.recolour_recolour_apply]
      refine congrArg (fun u => JacobiSeries.recolour ℚ u bchOpen) (funext fun i => ?_)
      fin_cases i <;> rfl

variable {c : C' → List C}
  (hc : IsJoining (skeletonKinds fun _ : C => false) (skeletonKinds fun _ : C' => false) c)

/-- **Joining one or two pieces on the left** is gluing the series that joins into their
colours. -/
theorem ofOpenSeries_joinPlainSeries_keptPieces
    (hlen : ∀ x, (∃ y, c x = [y]) ∨ ∃ a b, c x = [a, b])
    (G : GradedCompletion.space
      (TangleSpace.degreePart ℚ (fun _ : C ⊕ S => SiteKind.asterisk))) :
    ofOpenSeries (C' ⊕ S) (joinPlainSeries (isJoining_keptPieces hc) G) =
      keptPairing (kernelSeries c) (ofOpenSeries (C ⊕ S) G) := by
  set F := ofOpenSeries (C ⊕ S) G
  set z := JacobiSeries.recolour ℚ Sum.swap F with hz
  set P := JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl)
      (JacobiSeries.linksSeries ℚ (id : S → S)) *
    JacobiSeries.recolour ℚ (Sum.map Sum.inr Sum.inr) (kernelSeries c)
  have hY : JacobiSeries.recolour ℚ (Sum.inr : C ⊕ S → Empty ⊕ (C ⊕ S)) F =
      JacobiSeries.recolour ℚ (Sum.map id Sum.swap) (JacobiSeries.recolour ℚ Sum.inr z) := by
    simp only [hz, JacobiSeries.recolour_recolour_apply]
    refine congrArg (fun u => JacobiSeries.recolour ℚ u F) (funext fun x => ?_)
    simp
  have hk : kernelSeries (keptPieces S c) = JacobiSeries.recolour ℚ (Sum.map id Sum.swap)
      (JacobiSeries.recolour ℚ (Sum.map Sum.swap id) P) := by
    rw [kernelSeries_keptPieces c hlen, JacobiSeries.recolour_recolour_apply]
    refine congrArg (fun u => JacobiSeries.recolour ℚ u P) (funext fun x => ?_)
    rcases x with x | x <;> rfl
  have hfree := JacobiSeries.pairing_recolour_free (k := ℚ) (S := S ⊕ C)
    (Sum.swap : S ⊕ C' → C' ⊕ S) (id : Empty → Empty) P (JacobiSeries.recolour ℚ Sum.inr z)
  rw [Sum.map_id_id, JacobiSeries.recolour_id_apply] at hfree
  have hren : JacobiSeries.recolour ℚ (JacobiSeries.renamedColours id)
      (JacobiSeries.recolour ℚ (Sum.inr : _ → Empty ⊕ (S ⊕ C)) z) =
      JacobiSeries.recolour ℚ (Sum.map Sum.inr id) z := by
    rw [JacobiSeries.recolour_recolour_apply]
    refine congrArg (fun u => JacobiSeries.recolour ℚ u z) (funext fun x => ?_)
    rcases x with x | x <;> rfl
  have hfree' := JacobiSeries.pairing_recolour_free (k := ℚ) (S := C)
    (Sum.inr : S → Empty ⊕ S) (id : C' → C') z (kernelSeries c)
  rw [Sum.map_id_id (α := C'), JacobiSeries.recolour_id_apply] at hfree'
  have hlen' : ∀ x, (∃ y, keptPieces S c x = [y]) ∨ ∃ a b, keptPieces S c x = [a, b] := by
    rintro (x | s)
    · rcases hlen x with ⟨y, h⟩ | ⟨a, b, h⟩
      · exact Or.inl ⟨Sum.inl y, by simp [keptPieces, h]⟩
      · exact Or.inr ⟨Sum.inl a, Sum.inl b, by simp [keptPieces, h]⟩
    · exact Or.inl ⟨_, rfl⟩
  rw [FiniteTypeFoundations.ofOpenSeries_joinPlainSeries _ hlen', hY, hk,
    JacobiSeries.pairing_recolour_injective (e := (Sum.swap : S ⊕ C → C ⊕ S))
      (Function.LeftInverse.injective (g := Sum.swap) fun x => Sum.swap_swap x), hfree,
    JacobiSeries.pairing_comm P,
    JacobiSeries.pairing_linksSeries_mul _ _ (kernelSeries_mem_substantial c hlen), hren, hfree',
    keptPairing, JacobiSeries.pairing_comm (kernelSeries c)]
  simp only [JacobiSeries.recolour_recolour_apply]
  refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)
  rcases x with x | x <;> rfl

variable {L : Matrix S S ℚ} {u : JacobiSeries ℚ Empty}

/-- Joining one or two pieces commutes with integrating. -/
theorem integral_joinPlainSeries_short (hlen : ∀ x, (∃ y, c x = [y]) ∨ ∃ a b, c x = [a, b])
    {G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : C ⊕ S => SiteKind.asterisk))}
    {Gy : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : C => SiteKind.asterisk))}
    (hG : IsGaussianAlong L (ofOpenSeries (C ⊕ S) G))
    (hI : gaussianIntegralAlong L (ofOpenSeries (C ⊕ S) G) =
      JacobiSeries.recolour ℚ Empty.elim u * ofOpenSeries C Gy) :
    IsGaussianAlong L (ofOpenSeries (C' ⊕ S) (joinPlainSeries (isJoining_keptPieces hc) G)) ∧
      gaussianIntegralAlong L
          (ofOpenSeries (C' ⊕ S) (joinPlainSeries (isJoining_keptPieces hc) G)) =
        JacobiSeries.recolour ℚ Empty.elim u * ofOpenSeries C' (joinPlainSeries hc Gy) := by
  have hK := kernelSeries_mem_substantial c hlen
  rw [ofOpenSeries_joinPlainSeries_keptPieces hc hlen]
  have hR : gaussianRemainder L (keptPairing (kernelSeries c) (ofOpenSeries (C ⊕ S) G)) =
      keptPairing (kernelSeries c) (gaussianRemainder L (ofOpenSeries (C ⊕ S) G)) :=
    (keptPairing_recolour_inr_mul hK _ _).symm
  refine ⟨⟨hG.1, hR ▸ keptPairing_mem_substantial hK hG.2⟩, ?_⟩
  rw [gaussianIntegralAlong_eq_wick hG.1, hR, wick_keptPairing _ hK hG.2,
    ← gaussianIntegralAlong_eq_wick hG.1, hI, map_mul,
    JacobiSeries.recolour_recolour_apply (Empty.elim : Empty → C),
    show (Sum.inl ∘ Empty.elim : Empty → C ⊕ Empty) = Sum.inr from funext fun x => x.elim,
    keptPairing_recolour_inr_mul hK, map_mul, JacobiSeries.recolour_recolour_apply,
    show (Sum.elim id Empty.elim ∘ Sum.inr : Empty → C') = Empty.elim from funext fun x => x.elim,
    ofOpenSeries_joinPlainSeries hc hlen]
  simp only [keptPairing, JacobiSeries.recolour_recolour_apply]
  rfl

omit [Fintype C] [Fintype C'] [Fintype S] in
/-- Joining along equal pieces is joining along the same. -/
theorem joinPlainSeries_congr {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {d d' : X → List Y} (e : d = d')
    (h : IsJoining (skeletonKinds fun _ : Y => false) (skeletonKinds fun _ : X => false) d)
    (h' : IsJoining (skeletonKinds fun _ : Y => false) (skeletonKinds fun _ : X => false) d')
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk))) :
    joinPlainSeries h G = joinPlainSeries h' G := by
  subst e
  rfl

omit [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] hc in
/-- **Joining kept pieces commutes with integrating.** -/
theorem integral_joinPlainSeries (n : ℕ) :
    ∀ {C C' : Type} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] {c : C' → List C}
      (hc : IsJoining (skeletonKinds fun _ : C => false) (skeletonKinds fun _ : C' => false) c),
      (∀ x, c x ≠ []) → (∀ x, (c x).length ≤ n + 2) →
      ∀ (G : GradedCompletion.space
          (TangleSpace.degreePart ℚ (fun _ : C ⊕ S => SiteKind.asterisk)))
        (Gy : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : C => SiteKind.asterisk))),
        IsGaussianAlong L (ofOpenSeries (C ⊕ S) G) →
        gaussianIntegralAlong L (ofOpenSeries (C ⊕ S) G) =
          JacobiSeries.recolour ℚ Empty.elim u * ofOpenSeries C Gy →
        IsGaussianAlong L
            (ofOpenSeries (C' ⊕ S) (joinPlainSeries (isJoining_keptPieces hc) G)) ∧
          gaussianIntegralAlong L
              (ofOpenSeries (C' ⊕ S) (joinPlainSeries (isJoining_keptPieces hc) G)) =
            JacobiSeries.recolour ℚ Empty.elim u * ofOpenSeries C' (joinPlainSeries hc Gy) := by
  induction n with
  | zero =>
    intro C C' _ _ _ _ c hc hne hn G Gy hG hI
    refine integral_joinPlainSeries_short hc (fun x => ?_) hG hI
    match h : c x, hne x, hn x with
    | [], h0, _ => exact absurd rfl h0
    | [y], _, _ => exact Or.inl ⟨y, rfl⟩
    | [a, b], _, _ => exact Or.inr ⟨a, b, rfl⟩
    | a :: b :: d :: l, _, h3 => simp at h3
  | succ n ih =>
    intro C C' _ _ _ _ c hc hne hn G Gy hG hI
    let c₁ : C' → List (C' ⊕ {x // 2 ≤ (c x).length}) := fun x =>
      if h : 2 ≤ (c x).length then [Sum.inl x, Sum.inr ⟨x, h⟩] else [Sum.inl x]
    let c₂ : C' ⊕ {x // 2 ≤ (c x).length} → List C :=
      Sum.elim (fun x => if 2 ≤ (c x).length then (c x).take 1 else c x)
        fun x => (c x.1).drop 1
    have he : composePieces c₁ c₂ = c := by
      funext x
      by_cases h : 2 ≤ (c x).length
      · simp only [composePieces, c₁, c₂, dif_pos h, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Sum.elim_inl, Sum.elim_inr, if_pos h, List.take_append_drop]
      · simp [composePieces, c₁, c₂, h]
    have hsub : ∀ t, c₂ t ⊆ c (Sum.elim id Subtype.val t) := by
      rintro (x | x) a ha
      · simp only [c₂, Sum.elim_inl] at ha
        split at ha
        · exact List.mem_of_mem_take ha
        · exact ha
      · exact List.mem_of_mem_drop ha
    have hc₂ : IsJoining (skeletonKinds fun _ : C => false)
        (skeletonKinds fun _ : C' ⊕ {x // 2 ≤ (c x).length} => false) c₂ := by
      refine ⟨⟨?_, ?_, fun t => ?_⟩, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩
      · rintro (x | x)
        · simp only [c₂, Sum.elim_inl]
          split
          · exact (hc.toIsCutting.nodup x).sublist (List.take_sublist _ _)
          · exact hc.toIsCutting.nodup x
        · exact (hc.toIsCutting.nodup x.1).sublist (List.drop_sublist _ _)
      · intro t t' hne' a ha ha'
        have hx : Sum.elim id Subtype.val t = Sum.elim id Subtype.val t' := by
          by_contra hx
          exact hc.toIsCutting.disjoint _ _ hx (hsub t ha) (hsub t' ha')
        have hd : ∀ (x : C') (hx : 2 ≤ (c x).length), a ∈ c₂ (Sum.inl x) →
            a ∉ c₂ (Sum.inr ⟨x, hx⟩) := fun x hx h h' => by
          simp only [c₂, Sum.elim_inl, if_pos hx] at h
          exact List.disjoint_of_nodup_append
            ((List.take_append_drop 1 (c x)).symm ▸ hc.toIsCutting.nodup x) h h'
        rcases t with x | ⟨x, h⟩ <;> rcases t' with y | ⟨y, h'⟩ <;>
          simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hx <;> subst hx
        · exact hne' rfl
        · exact hd _ h' ha ha'
        · exact hd _ h ha' ha
        · exact hne' rfl
      · obtain ⟨x, hx⟩ := hc.1.2.2 t
        by_cases h : 2 ≤ (c x).length
        · rw [← List.take_append_drop 1 (c x), List.mem_append] at hx
          rcases hx with hx | hx
          · exact ⟨Sum.inl x, by simpa [c₂, h] using hx⟩
          · exact ⟨Sum.inr ⟨x, h⟩, hx⟩
        · exact ⟨Sum.inl x, by simpa [c₂, h] using hx⟩
    have hc₁ : IsJoining (skeletonKinds fun _ : C' ⊕ {x // 2 ≤ (c x).length} => false)
        (skeletonKinds fun _ : C' => false) c₁ := by
      have hm : ∀ x t, t ∈ c₁ x ↔ Sum.elim id Subtype.val t = x := by
        intro x t
        by_cases h : 2 ≤ (c x).length <;> rcases t with y | ⟨y, hy⟩ <;> simp [c₁, h]
        · exact fun e => h (e ▸ hy)
      refine ⟨⟨fun x => ?_, fun x y hxy t ht ht' => ?_, fun t => ⟨_, (hm _ t).mpr rfl⟩⟩,
        fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩
      · by_cases h : 2 ≤ (c x).length <;> simp [c₁, h]
      · exact hxy (((hm x t).mp ht).symm.trans ((hm y t).mp ht'))
    have h₂ := ih hc₂ (fun t => by
        rcases t with x | x
        · by_cases h : 2 ≤ (c x).length <;> simp [c₂, h, hne x]
        · exact fun e => absurd x.2 (by
            have := congrArg List.length e
            simp [c₂] at this
            omega)) (fun t => by
        rcases t with x | x
        · by_cases h : 2 ≤ (c x).length <;> simp [c₂, h]
          omega
        · have := hn x.1
          simp [c₂]
          omega) G Gy hG hI
    have h₁ := integral_joinPlainSeries_short hc₁ (fun x => by
        by_cases h : 2 ≤ (c x).length <;> simp [c₁, h]) h₂.1 h₂.2
    rwa [joinPlainSeries_joinPlainSeries _ _ (isJoining_composePieces
        (isJoining_keptPieces hc₁).toIsCutting (isJoining_keptPieces hc₂).toIsCutting),
      joinPlainSeries_joinPlainSeries _ _ (isJoining_composePieces hc₁.toIsCutting hc₂.toIsCutting),
      joinPlainSeries_congr ((composePieces_keptPieces c₁ c₂).trans (congrArg _ he)) _
        (isJoining_keptPieces hc),
      joinPlainSeries_congr he _ hc] at h₁

/-- **The lift of a glued series** is the joined lift. -/
theorem canonicalLift_glue {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {q : X → Y × ℕ} (hq : Function.Injective q) {d : Y → List X}
    (hd : IsJoining (skeletonKinds fun _ : X => false) (skeletonKinds fun _ : Y => false) d)
    (hsite : ∀ y, ∀ x ∈ d y, (q x).1 = y)
    (hord : ∀ y, (d y).Pairwise fun a b => (q a).2 < (q b).2) (a : CompletedChordAlgebra ℚ X) :
    canonicalLift (glue ℚ q (fun _ => false) a) = joinPlainSeries hd (canonicalLift a) := by
  refine Subtype.ext (funext fun n => intervalEquiv.injective ?_)
  change intervalEquiv (intervalEquiv.symm _) =
    intervalEquiv (joinPlain hd (intervalEquiv.symm _))
  rw [intervalEquiv_joinPlain, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    completedChordsToJacobi_glue hq hd hsite (fun y => ⟨d y, rfl, hord y⟩)]

omit hc [DecidableEq C] [Fintype C'] in
/-- The pieces of every strand, from the bottom, join the intervals. -/
theorem isJoining_sortByHeight {p : C → C' × ℕ} :
    IsJoining (skeletonKinds fun _ : C => false) (skeletonKinds fun _ : C' => false)
      (sortByHeight p) :=
  ⟨⟨nodup_sortByHeight p,
    fun _ _ h _ ha ha' => h (((mem_sortByHeight p).mp ha).symm.trans ((mem_sortByHeight p).mp ha')),
    fun _ => ⟨_, (mem_sortByHeight p).mpr rfl⟩⟩, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩

omit hc
variable {Y : CompletedChordAlgebra ℚ (C ⊕ S)} {y : CompletedChordAlgebra ℚ C}

/-- **Joining kept pieces keeps integrals.** -/
theorem IntegratesTo.glue (h : IntegratesTo L Y u y) (p : C → C' × ℕ)
    (hp : Function.Injective p) (hsurj : ∀ x, ∃ c, (p c).1 = x) :
    IntegratesTo L
      (glue ℚ (Sum.elim (fun c => (Sum.inl (p c).1, (p c).2)) fun s => (Sum.inr s, 0))
        (fun _ => false) Y) u
      (glue ℚ p (fun _ => false) y) := by
  have hd := isJoining_sortByHeight (p := p)
  have hY : canonicalLift (StrandChord.CompletedChordAlgebra.glue ℚ
      (Sum.elim (fun c => (Sum.inl (p c).1, (p c).2)) fun s => (Sum.inr s, 0))
      (fun _ => false) Y) = joinPlainSeries (isJoining_keptPieces hd) (canonicalLift Y) := by
    refine canonicalLift_glue ?_ _ ?_ ?_ Y
    · rintro (a | a) (b | b) e <;> simp at e ⊢
      · exact hp (Prod.ext e.1 e.2)
      · exact e
    · rintro (x | s) a ha
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
        exact congrArg Sum.inl ((mem_sortByHeight p).mp ht)
      · cases List.mem_singleton.mp ha
        rfl
    · rintro (x | s)
      · exact List.pairwise_map.mpr (pairwise_sortByHeight hp x)
      · exact List.pairwise_singleton _ _
  have hy := canonicalLift_glue hp hd (fun x a ha => (mem_sortByHeight p).mp ha)
    (pairwise_sortByHeight hp) y
  have hne : ∀ x, sortByHeight p x ≠ [] := fun x e => by
    obtain ⟨a, ha⟩ := hsurj x
    have := (mem_sortByHeight p).mpr ha
    simp [e] at this
  obtain ⟨h₁, h₂⟩ := integral_joinPlainSeries (Fintype.card C) hd hne
    (fun x => le_trans (List.Nodup.length_le_card (nodup_sortByHeight p x)) (Nat.le_add_right _ 2))
    _ _ h.gaussian h.integral
  exact ⟨hY ▸ h₁, by rw [hY, hy]; exact h₂⟩

end FiniteTypeFoundations

end
