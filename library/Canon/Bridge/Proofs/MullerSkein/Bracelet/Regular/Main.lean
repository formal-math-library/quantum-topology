/-
Regular bands over the curves of an integer lamination.
-/
import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Bridge.Proofs.MarkedSkein.Isotopy
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Regular.Exponent
import Canon.Lemmas.MarkedSurface.Isotopy
import Canon.MarkedSurface.Lamination

/-!
# Regular bands

The bands of a bracelet stand over smooth simple curves which may leave a marked point along the
boundary or along each other.  Shearing at one marked point after the other carries them to
bands over the curves of a smooth lamination, through isotopies of bands which keep the
exponents of Muller, by one isotopy of the surface which fixes the marked points.

## Main results

* `Canon.MarkedSurface.exists_regularBands`: bands regular at given marked points.
* `Canon.MarkedSurface.exists_regular`: the lamination of regular bands.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

open _root_.Skein _root_.Skein.MullerSkein.IsQuantumBracelet

variable {S : MarkedSurface} {k : ℕ}

/-- A loop and an arc do not stand over one curve. -/
lemma IsSimpleCurve.eq_true {a : Bool} {γ : ℝ → S.carrier} (h : IsSimpleCurve S a γ)
    (hS : S.BoundaryMarked) (hm : γ 0 ∈ S.marked) : a = true := by
  cases a
  · exact absurd hm (h.notMem_marked hS trivial)
  · rfl

/-- **Bands regular at given marked points.**  An isotopy of the surface which fixes the marked
points carries the curves of a simple family of bands to bands which are isotopic, have the same
exponents and are regular at the given marked points. -/
theorem exists_regularBands (hS : S.BoundaryMarked) (o : Manifold.Orientation (𝓡∂ 2) S.carrier)
    {a : Fin k → Bool} {γ : Fin k → ℝ → S.carrier} (h : IsSimpleFamily S a γ)
    {η : Fin k → ℝ → ℝ} {r : Fin k → ℝ}
    {T : Fin k → MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)}
    (hband : ∀ i, IsBandOver (T i) (γ i) (η i) (r i)) (P : Finset S.carrier)
    (hP : P ⊆ S.marked) :
    ∃ (H : unitInterval → S.carrier ≃ₜ S.carrier) (γ' : Fin k → ℝ → S.carrier)
      (T' : Fin k → MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)),
      Continuous (fun x : unitInterval × S.carrier => H x.1 x.2) ∧
      H 0 = Homeomorph.refl S.carrier ∧ (∀ u, ∀ x ∈ (S.marked : Set S.carrier), H u x = x) ∧
      (∀ i t, γ' i t = H 1 (γ i t)) ∧ IsSimpleFamily S a γ' ∧
      (∀ q ∈ P, IsRegularAt S a γ' q) ∧
      (∀ i, IsBandOver (T' i) (γ' i) (η i) (r i)) ∧
      (∀ i, Relation.EqvGen StatedTangle.IsotopicB (T i) (T' i)) ∧
      (∀ i, selfExponent o (S.marked : Set S.carrier) (γ' i) (η i) =
        selfExponent o (S.marked : Set S.carrier) (γ i) (η i)) ∧
      ∀ i j, crossExponent o (S.marked : Set S.carrier) (γ' i) (γ' j) =
        crossExponent o (S.marked : Set S.carrier) (γ i) (γ j) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Homeomorph.refl _, γ, T, continuous_snd, rfl, fun _ _ _ => rfl,
      fun _ _ => rfl, h, fun q hq => absurd hq (Finset.notMem_empty q), hband,
      fun i => .refl _, fun _ => rfl, fun _ _ => rfl⟩
  | insert p P hpP ih =>
    obtain ⟨H₀, γ₀, T₀, hH₀, hH₀0, hH₀M, hγ₀, hfam, hreg, hband₀, hiso, hself, hcross⟩ :=
      ih ((Finset.subset_insert p P).trans hP)
    have hp : p ∈ S.marked := hP (Finset.mem_insert_self p P)
    have hpi : ¬ (𝓡∂ 2).IsInteriorPoint p := fun hi =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi (hS hp)
    obtain ⟨H, d, hd⟩ := exists_isShearAt hfam hpi
    have hstep : ∀ i, ∃ T' : MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier),
        IsBandOver T' (shearCurve H (γ₀ i) 1) (η i) (r i) ∧
          Relation.EqvGen StatedTangle.IsotopicB (T₀ i) T' := fun i => by
      cases hi : a i
      · have : shearCurve H (γ₀ i) 1 = γ₀ i := funext fun t => hd.apply_loop hi _ t
        exact ⟨T₀ i, this.symm ▸ hband₀ i, .refl _⟩
      · obtain ⟨a', ha', -, hheight⟩ := exists_isSimpleCurve_of_isBandOver (hband₀ i)
        obtain ⟨hη, hsep⟩ := hheight (ha'.eq_true hS ((hfam.curve i).end_mem hi false))
        obtain ⟨T', hT', hiso'⟩ := exists_isotopicB_of_family hS (hband₀ i) hη hsep
          (Γ := shearCurve H (γ₀ i))
          (by have := hd.contMDiffOn_shearCurve hfam i; rwa [hi] at this)
          (fun u => hi ▸ (hd.isSimpleFamily hpi hfam u).curve i)
          (fun t _ => by rw [shearCurve, unitTime_zero, hd.zero]; rfl)
          (fun u b => hd.fixed _ _ ((hfam.curve i).end_mem hi b))
          (fun u t _ t' _ e => (H (unitTime u)).injective e)
        exact ⟨T', hT', .rel _ _ hiso'⟩
    choose T' hT' hiso' using hstep
    refine ⟨fun u => (H₀ u).trans (H u), fun i => shearCurve H (γ₀ i) 1, T', ?_, ?_, ?_, ?_,
      hd.isSimpleFamily hpi hfam 1, ?_, hT', fun i => (hiso i).trans _ _ _ (hiso' i), ?_, ?_⟩
    · exact hd.continuous.comp (continuous_fst.prodMk hH₀)
    · show (H₀ 0).trans (H 0) = _
      rw [hH₀0, hd.zero]
      rfl
    · intro u x hx
      show H u (H₀ u x) = x
      rw [hH₀M u x hx, hd.fixed u x hx]
    · intro i t
      show H (unitTime 1) (γ₀ i t) = H 1 (H₀ 1 (γ i t))
      rw [unitTime_one, hγ₀]
    · intro q hq
      rcases eq_or_ne q p with rfl | hne
      · exact hd.isRegularAt hfam
      · exact hd.isRegularAt_of_ne hfam hne
          (hreg q ((Finset.mem_insert.1 hq).resolve_left hne))
    · intro i
      rw [hd.selfExponent_eq hfam o, hself]
    · intro i j
      rw [hd.crossExponent_eq hS hfam o, hcross]

/-- A simple family whose inner points are not marked and which is regular at every marked point is
a crossingless diagram. -/
theorem IsSimpleFamily.isTransverseMulticurve_of_notMem {a : Fin k → Bool}
    {γ : Fin k → ℝ → S.carrier} (h : IsSimpleFamily S a γ)
    (hm : ∀ i, ∀ t ∈ innerDomain (a i), γ i t ∉ S.marked)
    (hreg : ∀ q ∈ S.marked, IsRegularAt S a γ q) : IsTransverseMulticurve S a γ := by
  have heq : ∀ {i j s t}, s ∈ innerDomain (a i) → t ∈ innerDomain (a j) → γ i s = γ j t →
      i = j ∧ ∃ m : ℤ, t = s + m := fun {i j s t} hs ht e => by
    obtain rfl := h.disjoint i j s hs t ht e
    exact ⟨rfl, (h.curve i).simple s hs t ht e⟩
  refine ⟨fun i => (h.curve i).periodic, fun i => (h.curve i).contMDiffOn,
    fun i => (h.curve i).velocity_ne, fun i hi b => ⟨(h.curve i).end_mem hi b,
      (hreg _ ((h.curve i).end_mem hi b)).1 (i, b) ⟨hi, rfl⟩⟩,
    fun i t ht => ⟨(h.curve i).interior t ht, hm i t ht⟩,
    fun i j s hs t ht e hne => absurd (heq hs ht e) hne,
    fun i j l r hr s hs t ht e _ => Or.inl (heq hr hs e), fun i j hi hj b c e hne r hr => ?_⟩
  exact (hreg _ ((h.curve i).end_mem hi b)).2 (i, b) (j, c) ⟨hi, rfl⟩ ⟨hj, e.symm⟩
    (fun he => hne ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩) r hr

/-- A simple family which is regular at every marked point is a crossingless diagram, if the marked
points are on the boundary. -/
theorem IsSimpleFamily.isTransverseMulticurve (hS : S.BoundaryMarked) {a : Fin k → Bool}
    {γ : Fin k → ℝ → S.carrier} (h : IsSimpleFamily S a γ)
    (hreg : ∀ q ∈ S.marked, IsRegularAt S a γ q) : IsTransverseMulticurve S a γ :=
  h.isTransverseMulticurve_of_notMem (fun i _ ht => (h.curve i).notMem_marked hS ht) hreg

/-- **The lamination of regular bands.**  The curves of the bands over an integer lamination are
carried, by an isotopy of the surface which fixes the marked points, to the curves of a smooth
lamination with the same weights; the bands over the new curves, at the same heights, are
isotopic to the old ones and have the same exponents. -/
theorem exists_regular (hS : S.BoundaryMarked) (o : Manifold.Orientation (𝓡∂ 2) S.carrier)
    {μ : Set S.carrier →₀ ℕ}
    (hμ : _root_.MarkedSurface.IsIntegerLamination (S.marked : Set S.carrier) μ)
    {C : Fin k → Set S.carrier} {γ : Fin k → ℝ → S.carrier} {η : Fin k → ℝ → ℝ} {r : Fin k → ℝ}
    {T : Fin k → MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)}
    (hC : (List.ofFn C).Perm μ.support.toList)
    (hband : ∀ i, γ i '' Icc 0 1 = C i ∧ IsBandOver (T i) (γ i) (η i) (r i)) :
    ∃ (X : IntegerLamination S) (e : Fin k ≃ Fin X.numCurves)
      (T' : Fin k → MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier))
      (H : unitInterval → S.carrier ≃ₜ S.carrier),
      Continuous (fun x : unitInterval × S.carrier => H x.1 x.2) ∧
      H 0 = Homeomorph.refl S.carrier ∧ (∀ u, ∀ x ∈ (S.marked : Set S.carrier), H u x = x) ∧
      (∀ i, H 1 '' C i = X.component (e i) ∧ X.curve (e i) '' Icc 0 1 = X.component (e i) ∧
        X.weight (e i) = μ (C i) ∧ IsBandOver (T' i) (X.curve (e i)) (η i) (r i) ∧
        (Quot.mk _ (T i) : StatedTangle.Class (𝓡∂ 2) (S.marked : Set S.carrier) Unit) =
          Quot.mk _ (T' i) ∧
        selfExponent o (S.marked : Set S.carrier) (X.curve (e i)) (η i) =
          selfExponent o (S.marked : Set S.carrier) (γ i) (η i)) ∧
      ∀ i j, crossExponent o (S.marked : Set S.carrier) (X.curve (e i)) (X.curve (e j)) =
        crossExponent o (S.marked : Set S.carrier) (γ i) (γ j) := by
  classical
  have hmem : ∀ i, C i ∈ μ.support := fun i =>
    Finset.mem_toList.1 (hC.subset (List.mem_ofFn.2 ⟨i, rfl⟩))
  have hCinj : Function.Injective C :=
    List.nodup_ofFn.1 (hC.nodup_iff.2 (Finset.nodup_toList _))
  choose a ha himg hheight using fun i => exists_isSimpleCurve_of_isBandOver (hband i).2
  have hfam : IsSimpleFamily S a γ := ⟨ha, fun i j s hs t ht e => by
    by_contra hij
    have h1 : γ i s ∈ C i := by
      rw [← (hband i).1, ← himg i]
      exact mem_image_of_mem _ (innerDomain_subset _ hs)
    have h2 : γ i s ∈ C j := by
      rw [e, ← (hband j).1, ← himg j]
      exact mem_image_of_mem _ (innerDomain_subset _ ht)
    exact (ha i).notMem_marked hS hs
      ((hμ.2 _ (hmem i) _ (hmem j) (hCinj.ne hij)).1 ⟨h1, h2⟩)⟩
  obtain ⟨H, γ', T', hH, hH0, hHM, hγ', hfam', hreg, hband', hTT', hself, hcross⟩ :=
    exists_regularBands hS o hfam (fun i => (hband i).2) S.marked subset_rfl
  let D : CurveDiagram S := ⟨k, a, γ', hfam'.isTransverseMulticurve hS hreg⟩
  have hcomp : ∀ i, H 1 '' C i = D.component i := fun i => by
    show _ = γ' i '' paramDomain (a i)
    rw [← (hband i).1, ← himg i, image_image]
    exact image_congr fun t _ => (hγ' i t).symm
  have hMfix : H 1 '' (S.marked : Set S.carrier) = (S.marked : Set S.carrier) := by
    refine (image_congr fun x hx => hHM 1 x hx).trans (image_id _)
  have hcross' : D.IsCrossingless := fun i j s hs t ht e => by
    obtain rfl := hfam'.disjoint i j s hs t ht e
    exact ⟨rfl, (hfam'.curve i).simple s hs t ht e⟩
  have hirr : D.IsIrreducible := by
    refine ⟨hcross', fun i => ?_⟩
    have h1 : (D.single i).IsIrreducible := by
      refine (D.single i).isIrreducible_of_image rfl
        (fun a b s hs t ht e =>
          ⟨Subsingleton.elim (α := Fin 1) a b, (hcross' i i s hs t ht e).2⟩) ?_
      rw [CurveDiagram.single_image i, ← hcomp i, ← hMfix]
      exact (hμ.1 _ (hmem i)).1.image (H 1)
    exact h1.2 (0 : Fin 1)
  have hAI : ∀ i, _root_.MarkedSurface.AmbientIsotopic (S.marked : Set S.carrier) (C i)
      (D.component i) := fun i => ⟨H, hH, hH0, hHM, hcomp i⟩
  let X : IntegerLamination S :=
    { toCurveDiagram := D
      isIrreducible := hirr
      weight := fun i => μ (C i)
      weight_pos := fun i => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (hmem i))
      not_isotopic := fun i j hij he => by
        have h1 := CurveDiagram.IsIsotopic.ambientIsotopic he
        rw [CurveDiagram.single_image i, CurveDiagram.single_image j] at h1
        exact (hμ.2 _ (hmem i) _ (hmem j) (hCinj.ne hij)).2
          (_root_.MarkedSurface.exists_isotopy_trans
            (_root_.MarkedSurface.exists_isotopy_trans (hAI i) h1)
            (_root_.MarkedSurface.exists_isotopy_symm (hAI j))) }
  refine ⟨X, Equiv.refl _, T', H, hH, hH0, hHM, fun i => ⟨hcomp i, ?_, rfl, hband' i,
    Quot.eqvGen_sound (hTT' i), hself i⟩, hcross⟩
  show γ' i '' Icc 0 1 = γ' i '' paramDomain (a i)
  cases hi : a i
  · rw [show paramDomain false = univ from rfl, image_univ]
    simpa using ((hfam'.curve i).periodic hi).image_Icc one_pos 0
  · rfl

end Canon.MarkedSurface

end
