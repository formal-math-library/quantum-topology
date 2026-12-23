/-
The top generator of a two-handle cobordism is unique.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopBands
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopTorsion
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopValue
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber

/-!
# The top generator of a two-handle cobordism is unique

When the number `(c₁² - 2 χ - 3 σ) / 4` of a class of triangles exists, the vertex between the
meridians and the framings has torsion.  Then each other pair of their circles bounds a lens, across
which the degree drops by one.  So a top generator has the first corner of every lens, and there is
just one.

## Main results

* `AdditionalLemmas.AbsoluteGrading.eq_of_isTopIntersectionPoint`: there is just one top generator.
-/

open Set Function HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.AbsoluteGrading

/-- A top generator with torsion has the first corner of each lens. -/
theorem apply_eq_of_isLens {D : PointedDiagram}
    (hne : ∀ i j, i ≠ j → Disjoint (range (D.lower i)) (range (D.upper j))) {i : Fin D.d}
    {R : Set D.Surface} {top bot : D.Surface} (hR : HS.IsLens D i R top bot)
    (hw : ∀ m, D.w m ∉ R) {θ : D.Generator} (ht : IsTorsionAt D θ)
    (htop : ∀ y, ∃ m : ℤ, 0 ≤ m ∧ D.HasDegreeDifference θ y m) {P : Fin D.d → D.Surface}
    (hP : ∀ k, P k ∈ range (D.lower k) ∩ range (D.upper k))
    (hθ : θ.1 = SymmetricProductSpace.mk P) : P i = top := by
  have hi := hP i
  rw [hR.inter_eq] at hi
  refine hi.resolve_right fun hb => ?_
  have hQ : ∀ k, update P i top k ∈ range (D.lower k) ∩ range (D.upper k) := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · rw [update_self, hR.inter_eq]
      exact mem_insert _ _
    · rw [update_of_ne hk]
      exact hP k
  let y : D.Generator := ⟨SymmetricProductSpace.mk (update P i top), ⟨_, fun k => (hQ k).1, rfl⟩,
    ⟨_, fun k => (hQ k).2, rfl⟩⟩
  obtain ⟨m, hm, h⟩ := htop y
  have := ht _ (h.trans (hasDegreeDifference_of_lens hne hR hw (x := y) (fun k => (hQ k).1)
    (update_self ..) rfl (by
      rw [hθ, update_idem, ← show P i = bot from hb, update_eq_self])))
  omega

/-- **Just one top generator** in subordinate position, when one has torsion. -/
theorem eq_of_isTorsionAt {B : PointedDiagram} (hk : B.k = 1) (m : Fin B.k) {n : ℕ}
    (hs : HasSubordinatePosition B.lower B.upper (B.w m) n) {θ θ' : B.Generator}
    (ht : IsTorsionAt B θ)
    (hθ : IsTopIntersectionPoint (range ∘ B.lower) (range ∘ B.upper) (B.w m) θ.1)
    (hθ' : IsTopIntersectionPoint (range ∘ B.lower) (range ∘ B.upper) (B.w m) θ'.1) : θ' = θ := by
  obtain ⟨σ, L, -, hne, honce, hband⟩ := exists_bands_of_isTorsionAt hk m hs ht
  -- renumber the upper circles
  have hcs : Manifold3.circleSet (B.upper ∘ σ) = Manifold3.circleSet B.upper :=
    σ.surjective.iUnion_comp fun j => range (B.upper j)
  have hc : IsDiagramFamily B (B.upper ∘ σ) :=
    { isSmoothEmbedding := fun i => B.upper_isSmoothEmbedding (σ i)
      disjoint := fun i j hij => B.upper_disjoint (σ.injective.ne hij)
      w_notMem := fun k => by rw [hcs]; exact (isDiagramFamily_upper B).w_notMem k
      component := by rw [hcs]; exact (isDiagramFamily_upper B).component }
  have hx : CurveFamily.Crosses B.lower (B.upper ∘ σ) := fun i j => B.transverse i (σ j)
  set D := withCircles (isDiagramFamily_lower B) hc hx
  let g : B.Generator ≃ D.Generator := Equiv.setCongr (by
    show _ = torus (range ∘ B.lower) ∩ torus (range ∘ B.upper ∘ σ)
    rw [← comp_assoc, torus_comp_perm])
  have hiff := hasDegreeDifference_reorder_iff σ hc hx g fun _ => rfl
  have hD : ∀ i j, i ≠ j → Disjoint (range (D.lower i)) (range (D.upper j)) := fun i j hij =>
    hne i (σ j) (σ.injective.ne hij.symm)
  have htop : ∀ {x : B.Generator},
      IsTopIntersectionPoint (range ∘ B.lower) (range ∘ B.upper) (B.w m) x.1 →
      ∀ y, ∃ m : ℤ, 0 ≤ m ∧ D.HasDegreeDifference (g x) y m := fun {x} h y => by
    obtain ⟨y, rfl⟩ := g.surjective y
    obtain ⟨d, hd, h⟩ := exists_hasDegreeDifference_of_isTop hk h y
    exact ⟨d, hd, (hiff x y d).2 h⟩
  have htD : IsTorsionAt D (g θ) := fun n hn => ht n ((hiff θ θ n).1 hn)
  have htD' : IsTorsionAt D (g θ') :=
    let ⟨_, _, h⟩ := htop hθ (g θ')
    isTorsionAt_of_hasDegreeDifference htD h
  have hpt : ∀ x : D.Generator, ∃ P : Fin D.d → D.Surface,
      (∀ k, P k ∈ range (D.lower k) ∩ range (D.upper k)) ∧ x.1 = SymmetricProductSpace.mk P := by
    rintro ⟨_, ⟨P, hP, rfl⟩, Q, hQ, he⟩
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 he
    refine ⟨P, fun k => ⟨hP k, ?_⟩, rfl⟩
    have h : P k ∈ range (D.upper (τ k)) := (congrFun hτ k).symm ▸ hQ (τ k)
    rwa [show τ k = k from by_contra fun e => disjoint_left.1 (hD k _ (Ne.symm e)) (hP k) h] at h
  obtain ⟨P, hP, hPθ⟩ := hpt (g θ)
  obtain ⟨Q, hQ, hQθ⟩ := hpt (g θ')
  refine g.injective (Subtype.ext (hQθ.trans ((congrArg _ (funext fun i => ?_)).trans hPθ.symm)))
  by_cases hi : i ∈ L
  · obtain ⟨p, hp⟩ := ncard_eq_one.1 (honce i hi)
    exact (hp.subset (hQ i)).trans (hp.subset (hP i)).symm
  · obtain ⟨G, hG, hoff, hl, hu⟩ := hband i hi
    have hoff' : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∉ othersOfPair D i := fun p hp h =>
      hoff p hp (h.imp_right (Or.imp_right (Or.imp_right fun h => by
        obtain ⟨j, hj, hjG⟩ := mem_iUnion₂.1 h
        exact mem_iUnion₂.2 ⟨σ j, σ.injective.ne hj, hjG⟩)))
    obtain ⟨R, top, bot, -, hR, hw, -⟩ :=
      exists_bandPairSwap (D := D) hG hoff' hl hu
    exact (apply_eq_of_isLens hD hR hw htD' (htop hθ') hQ hQθ).trans
      (apply_eq_of_isLens hD hR hw htD (htop hθ) hP hPθ).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d n : ℕ} {a b c : Fin d → Circle → S} {z : S} {x v θ θ' : SymmetricProductSpace S d}

/-- **The top generator of a two-handle cobordism is unique**: where the number
`(c₁² - 2 χ - 3 σ) / 4` of a class of triangles exists there is just one. -/
theorem eq_of_isTopIntersectionPoint
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v} {r : ℚ}
    (h : HasTriangleShift z n ψ r) (hθ : IsTopIntersectionPoint (range ∘ b) (range ∘ c) z θ)
    (hθ' : IsTopIntersectionPoint (range ∘ b) (range ∘ c) z θ') : θ' = θ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨P, -, rfl⟩ := hθ.1.1
    obtain ⟨Q, -, rfl⟩ := hθ'.1.1
    rw [Subsingleton.elim P Q]
  obtain ⟨h, q, -, hq, -⟩ := h
  have hcomp : ∀ {f : Fin d → Circle → S}, IsAttachingFamily f z → ∀ p ∉ ⋃ i, range (f i),
      ∃! _ : Fin 1, z ∈ connectedComponentIn (⋃ i, range (f i))ᶜ p := fun hf p hp =>
    ⟨0, hf.2.2.1.subset_connectedComponentIn hp subset_rfl hf.2.2.2,
      fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨⟨hS, -, hb, hc, -, -, hbc, -⟩, -⟩ := id h
  let B : PointedDiagram :=
    { genus := d
      k := 1
      d := d
      d_add_one := rfl
      d_pos := hd
      Surface := S
      isOfType := hS
      lower := b
      upper := c
      w := fun _ => z
      lower_isSmoothEmbedding := hb.1
      upper_isSmoothEmbedding := hc.1
      lower_disjoint := hb.2.1
      upper_disjoint := hc.2.1
      transverse := fun i j s t e h0 => hbc i j s t e (by simp [crossingSign, h0])
      w_injective := fun _ _ _ => Subsingleton.elim _ _
      w_notMem := fun _ h => h.elim hb.2.2.2 hc.2.2.2
      lower_component := hcomp hb
      upper_component := hcomp hc }
  exact congrArg Subtype.val (eq_of_isTorsionAt (B := B) rfl 0 h.2 (θ := ⟨θ, hθ.1⟩)
    (θ' := ⟨θ', hθ'.1⟩) (isTorsionAt_of_chernSquare (B := B) rfl hd 0 h hq) hθ hθ')

end AdditionalLemmas.AbsoluteGrading

end
