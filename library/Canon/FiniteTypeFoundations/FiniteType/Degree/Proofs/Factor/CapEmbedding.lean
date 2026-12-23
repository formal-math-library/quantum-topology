/-
A body in a box above a product layer pulled down into a copy of a sum with a cap.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.Charts
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.Finger
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Factor.BodyEmbedding

/-!
# A sum with a cap at the bottom of a stacked cobordism

Let a box body carrying a cap of genus `m`, with the parametrisation of the cap on its bottom and
its sides, be placed in the interior of the upper factor of a cobordism stacked on a product layer,
inside a closed set with connected complement.  A finger from the middle of its bottom face to the
middle of the right part of the seam makes an embedded copy of the sum of the layer with the cap at
the bottom of the cobordism, which agrees with the placed body on a given compact part of its
interior and meets the closed set in it alone.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_capEmbedding`: the embedding.
-/

open AlgebraicTopology Set Topology TopManifold Real

noncomputable section

namespace FiniteTypeFoundations.Cobordism

open FiniteTypeFoundations.LocalDegree

variable {g f m : ℕ}

/-- **A sum with a cap at the bottom**, through a placed box body above the layer. -/
theorem exists_capEmbedding {M : Cobordism g f} {X : Cobordism g f}
    {i : C(M.carrier, X.carrier)} {j : C((Cobordism.identity f).carrier, X.carrier)}
    (hi : IsEmbedding i) (hj : IsEmbedding j) (hcov : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ x, a = M.bottom x ∧ b = (Cobordism.identity f).top x)
    (ht : ∀ x, X.top x = i (M.top x)) (hbo : ∀ x, X.bottom x = j ((Cobordism.identity f).bottom x))
    (hu : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 - 1 → X.side p = i (M.side q))
    (hdn : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → X.side p = j ((Cobordism.identity f).side q))
    {cap : Cobordism m 0} {V : Set Space} (hV : IsBoxBody V) (φ : cap.carrier ≃ₜ V)
    (hside : ∀ q, (φ (cap.side q) : Space) = q - vertical)
    (hbot : ∀ x, (φ (cap.bottom x) : Space) = x - vertical - vertical)
    {N : Cobordism (f + m) (f + 0)} {iN : C((Cobordism.identity f).carrier, N.carrier)}
    {jN : C(cap.carrier, N.carrier)}
    (hiN : IsEmbedding iN) (hjN : IsEmbedding jN) (hcovN : range iN ∪ range jN = univ)
    (hmN : ∀ a b, iN a = jN b ↔ ∃ y z, a = (Cobordism.identity f).side (rightFace y z) ∧
      b = cap.side (leftFace y z))
    (hb₁ : ∀ x, N.bottom (sumLeft f 0 x) = iN ((Cobordism.identity f).bottom x))
    (hb₂ : ∀ x, N.bottom (sumRight f 0 x) = jN (cap.bottom x))
    (hs₁ : ∀ p q : sideFaces,
      (p : Space) 0 = sideLeftCoord f f m 0 ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      N.side p = iN ((Cobordism.identity f).side q))
    (hs₂ : ∀ p q : sideFaces,
      (p : Space) 0 = sideRightCoord f f m 0 ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      N.side p = jN (cap.side q))
    {e : Space → X.carrier} (hec : ContinuousOn e V)
    (hei : InjOn e V)
    {A : Set X.carrier} (hA : IsClosed A) (hAi : A ⊆ i '' manifoldInterior 3 M.carrier)
    (heA : e '' V ⊆ A)
    (hconn : IsPreconnected (manifoldInterior 3 X.carrier \ (range j ∪ A)))
    {η : ℝ} {ψ : Space → X.carrier} {C : Set X.carrier} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hψ : IsOpenEmbedding ψ) (hψi : ∀ u, ψ u ∈ manifoldInterior 3 X.carrier)
    (hψc : Carries spaceClass (localClass X.orientation) ψ 0) (hC : IsClosed C)
    (hψC : range ψ ⊆ C) (hCj : Disjoint C (range j)) (hψA : ∀ u, ψ u ∈ A ↔ 0 ≤ u 2)
    (hψe : ∀ u : Space, u 2 = 0 → ψ u = e !₂[η * arctan (u 0), η * arctan (u 1), -2])
    {K : Set Space} (hK : IsCompact K) (hKi : K ⊆ interior V) :
    ∃ J : C(N.carrier, X.carrier), IsEmbedding J ∧ (∀ x, J (N.bottom x) = X.bottom x) ∧
      (∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
        (q : Space) 2 = 2 * (p : Space) 2 + 1 → X.side p = J (N.side q)) ∧
      (∀ a, J a ∈ range X.param → a ∈ range N.bottom ∪ range N.side) ∧
      (∀ v : V, (v : Space) ∈ K → J (jN (φ.symm v)) = e v) ∧
      ∀ a, J a ∈ A → J a ∈ e '' V := by
  have := X.isTopologicalManifold.t2Space
  have := (Cobordism.identity f).compactSpace
  have hoff := interior_sdiff_range_lower hi hcov hm ht hu
  have hAj : Disjoint A (range j) := disjoint_left.2 fun x hx =>
    (hoff.symm.subset (hAi hx)).2
  obtain ⟨η', β, hη', hη'1, hβ, hβi, hβc, hβC, hβj, hβb⟩ :=
    exists_seamChart m hi hj hcov hm hdn (hC.union hA) (hCj.union_left hAj)
  obtain ⟨w, r, τ, hw2, hr, hτc, hτi, hτ⟩ := X.exists_finger
    ((isCompact_range j.continuous).isClosed.union hA) hconn hψ hψi hψc
    (fun u => (or_iff_right fun h => disjoint_left.1 hCj (hψC ⟨u, rfl⟩) h).trans (hψA u))
    hβ hβi hβc
    (fun u => (or_iff_left fun h => disjoint_left.1 hβC ⟨u, rfl⟩ (Or.inr h)).trans (hβj u))
    (disjoint_left.2 fun x hx hx' => disjoint_left.1 hβC hx' (Or.inl (hψC hx)))
  -- the box in the layer
  let c : Space → X.carrier := fun v => j (seamRight f m (v + vertical))
  set B : Set Space := {q | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ q 2 ∈ Icc (-2 : ℝ) 0} with hB
  have hcube : ∀ v ∈ B, v + vertical ∈ {q : Space | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ |q 2| ≤ 1} :=
    fun v hv => ⟨by simpa [vertical] using hv.1, by simpa [vertical] using hv.2.1, by
      simp [vertical, abs_le]
      constructor <;> linarith [hv.2.2.1, hv.2.2.2]⟩
  have hsq : ∀ {t : ℝ}, 0 < t → t ≤ 1 / 100 → ∀ u, |t * arctan u| < 1 := fun {t} h0 h1 u => by
    have := abs_lt.2 ⟨neg_pi_div_two_lt_arctan u, arctan_lt_pi_div_two u⟩
    rw [abs_mul, abs_of_pos h0]
    nlinarith [pi_lt_four, abs_nonneg (arctan u)]
  obtain ⟨G, hGc, hGi, hGb, hGK, hGo⟩ := exists_bodyEmbedding hV (c := c) (e := e) (τ := τ)
    hr (a₀ := fun u => η' * arctan u) (a₁ := fun u => η' * arctan u)
    (b₀ := fun u => η * arctan (w 0 + u)) (b₁ := fun u => η * arctan (w 1 + u))
    ⟨by fun_prop, arctan_strictMono.const_mul hη', by simp, hsq hη' hη'1⟩
    ⟨by fun_prop, arctan_strictMono.const_mul hη', by simp, hsq hη' hη'1⟩
    ⟨by fun_prop, (arctan_strictMono.comp (strictMono_id.const_add (w 0))).const_mul hη,
      fun u => hsq hη hη1 _⟩
    ⟨by fun_prop, (arctan_strictMono.comp (strictMono_id.const_add (w 1))).const_mul hη,
      fun u => hsq hη hη1 _⟩
    hB (j.continuous.comp ((seamRight f m).continuous.comp
      (continuous_id.add continuous_const))).continuousOn
    (fun a ha b hb h => add_right_cancel
      (injOn_seamRight f m (hcube a ha) (hcube b hb) (hj.injective h)))
    hec hei (disjoint_left.2 fun x ⟨v, _, hv⟩ hx => disjoint_left.1 hAj (heA hx) ⟨_, hv⟩)
    hτc hτi (fun q h0 h1 => by
      obtain ⟨k0, k1, k2⟩ := hτ q h0 h1
      refine ⟨fun h => ?_, fun h => ?_, fun h => ⟨?_, fun hm => (k2 h).2 (Or.inr (heA hm))⟩⟩
      · rw [k0 h, hβb q h]
        exact congrArg (fun p => j (seamRight f m p))
          (space_ext (by simp [vertical]) (by simp [vertical]) (by simp [vertical]))
      · rw [k1 h, hψe _ (by simp [hw2, h, vertical])]
        exact congrArg e (space_ext (by simp [vertical]) (by simp [vertical]) (by simp))
      · rintro ⟨v, -, hv⟩
        exact (k2 h).2 (Or.inl ⟨_, hv⟩))
    hK hKi
  -- the parts of the image
  have hparts : ∀ v ∈ V,
      ¬ (v 2 ≤ 0 ∧ (v 2 = -2 ∨ |v 0| = 1 ∨ |v 1| = 1)) →
      (G v ∈ range j ∧ G v ∉ range X.param ∧ G v ∉ range (j ∘ seamLeft f m)) ∨
        G v ∈ manifoldInterior 3 X.carrier \ (range j ∪ A) ∨ G v ∈ e '' V := by
    intro v hv hn
    rcases hGo v hv hn with (⟨q, ⟨hq0, hq1, hq2⟩, hq⟩ | ⟨q, ⟨hq0, hq1, hq2⟩, hq⟩) | h
    · refine Or.inl ⟨⟨_, hq⟩, ?_⟩
      set p := q + vertical with hp
      have p0 : |p 0| < 1 := by simpa [hp, vertical] using hq0
      have p1 : |p 1| < 1 := by simpa [hp, vertical] using hq1
      have p2 : p 2 ∈ Ioc (-1 : ℝ) 1 := by
        constructor <;> simp [hp, vertical] <;> linarith [hq2.1, hq2.2]
      have hz : |p 2| ≤ 1 := abs_le.2 ⟨p2.1.le, p2.2⟩
      obtain ⟨s1, s2⟩ := seamRight_apply f m p0.le p1.le hz
      rw [← hq]
      refine ⟨fun hpar => ?_, fun ⟨a, ha⟩ => ?_⟩
      · rcases mem_bottom_or_side_of_lower hj hm ht hbo hu hdn hpar with ⟨x, hx⟩ | ⟨s, hs⟩
        · have h2 : ((seamRight f m p).2 : ℝ) = -1 :=
            congrArg (fun a : (Cobordism.identity f).carrier => (a.2 : ℝ))
              (hx.symm.trans (productParam_bottom x))
          linarith [p2.1, s2.symm.trans h2]
        · obtain ⟨e1, -⟩ := identity_side_apply f s
          rw [hs, s1] at e1
          have k0 := congrArg (fun p : Space => p 0) e1
          have k1 := congrArg (fun p : Space => p 1) e1
          simp at k0 k1
          have hR : |rightMix f m (p 0) (p 1) (p 2)| < 1 := abs_lt.2
            ⟨(abs_lt.1 (abs_leftMix_one_lt hz)).1.trans (leftMix_one_eq.trans_lt
              (strictMono_rightMix (f := f) (m := m) (y := p 1) hz (abs_lt.1 p0).1)),
              lt_of_lt_of_eq (strictMono_rightMix (f := f) (m := m) (y := p 1) hz (abs_lt.1 p0).2)
                rightMix_one⟩
          have hs1 := s.2.1
          rw [← k0, ← k1] at hs1
          exact (max_lt hR p1).ne hs1
      · have := ((seamLeft_eq_seamRight_iff f m a p0.le p1.le hz).1 (hj.injective ha)).1
        linarith [(abs_lt.1 p0).1]
    · exact Or.inr (Or.inl (hq ▸ (hτ q hq0 hq1).2.2 hq2))
    · exact Or.inr (Or.inr h)
  obtain ⟨J, hJ, hJb, hJs, hJp, hJG, hJi⟩ := exists_sumEmbedding hV.bounds φ hside hbot hj hbo hdn
    (fun a => mem_bottom_or_side_of_lower hj hm ht hbo hu hdn) hiN hjN hcovN hmN hb₁ hb₂ hs₁ hs₂
    hGc hGi hGb fun v hv hn => by
      rcases hparts v hv hn with ⟨-, h⟩ | h | h
      · exact h
      · exact ⟨fun hp => h.1 (X.range_param.le hp), fun ⟨a, ha⟩ => h.2 (Or.inl ⟨_, ha⟩)⟩
      · have hx := hoff.symm.subset (hAi (heA h))
        exact ⟨fun hp => hx.1 (X.range_param.le hp), fun ⟨a, ha⟩ => hx.2 ⟨_, ha⟩⟩
  refine ⟨J, hJ, hJb, hJs, hJp, fun v hv => (hJG v).trans (hGK hv), fun a ha => ?_⟩
  rcases hcovN.symm.subset (mem_univ a) with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact absurd ⟨_, (hJi b).symm⟩ (disjoint_left.1 hAj ha)
  · rw [← φ.symm_apply_apply b, hJG] at ha ⊢
    by_cases hbd : (φ b : Space) 2 ≤ 0 ∧
        ((φ b : Space) 2 = -2 ∨ |(φ b : Space) 0| = 1 ∨ |(φ b : Space) 1| = 1)
    · exact absurd ⟨_, (hGb _ (φ b).2 hbd.1 hbd.2).symm⟩ (disjoint_left.1 hAj ha)
    · rcases hparts _ (φ b).2 hbd with ⟨h, -⟩ | h | h
      · exact absurd h (disjoint_left.1 hAj ha)
      · exact absurd (Or.inr ha) h.2
      · exact h

end FiniteTypeFoundations.Cobordism

end
