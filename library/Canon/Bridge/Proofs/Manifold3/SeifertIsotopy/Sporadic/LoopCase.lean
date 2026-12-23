/-
The feet of two saddles where every arc is a loop.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Sporadic.FacePair
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CollarLoop

/-!
# The case of loops

Where every cycle of a side is one closed arc, the face beside the arc `k` of a saddle has a second
arc beside it, and the degrees of the map of the saddle show that this is the arc `k + 1` and that
no other arc is beside the face. So the class of the saddle has a simple foot in that face. The
faces of two saddles at different pairs of arcs are different, so their feet form one simple path.

## Main results

* `Manifold3.SeifertIsotopy.IsPushed.exists_loopFace`
* `Manifold3.SeifertIsotopy.IsPushed.exists_loopFoot`
-/

open Set Function Filter Topology Port Surface AlgebraicTopology Bruschlinsky
open scoped Manifold unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} [NeZero n] {j : C(S, M)} {P : Finset S}
  {cc : ZMod n → C(I, S)} {U U' : Set M} {Φ Φ' : C(SolidTorus, M)} {b b' : ℤ → C(I, Cover)}
  {sh sh' q q' t' t'' : ℤ} {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M} {c d t t₀ : ℝ} {η : I}

namespace IsPushed

variable (hp : IsPushed h γ Θ c d t Φ b sh t' η) (hoff : ∀ x ∈ openSolidTorus, Φ x ∉ range γ)
  (hs : IsGraphSide j P cc U Φ b sh q t') (hs' : IsGraphSide j P cc U' Φ' b' sh' q' t'')
  (hP : IsArcGraph P cc) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, cc l 0 = v)
  (hUU : Disjoint U U')
  (hcov : ∀ y ∈ graph P cc, ∀ᶠ z in 𝓝 y, j z ∈ U ∪ U' ∨ z ∈ graph P cc)
  (hmeet : ∀ x, (connectedComponent x ∩ graph P cc).Nonempty)
  (hS : Port.IsOrientableManifold 2 S) {N : ℕ} (hN : IsHomologyFinite S N)
  (hχ : ∀ (l : ℤ) (y : S), IsAdjacentFace j Φ b l (connectedComponentIn (graph P cc)ᶜ y) →
    AlgebraicTopology.eulerCharacteristic ↥(connectedComponentIn (graph P cc)ᶜ y) = 0)
  (hd : IsMeridianDiscSide j (graph P cc) Φ' b' sh' n) (ht₀ : t₀ ∈ Icc c d)
  (hjt : ∀ z, h (j z) = t₀) (hdom : ∀ x, h (Φ (coverMap x)) = t₀ → x ∈ pushDomain h Φ c d η)
  (hknot : ∀ z, j z ∈ range γ → z ∈ graph P cc) (hg : HasCircleMap j (graph P cc) Φ)
  (hfree : ∀ w, IsFreeGroup (FundamentalGroup (LevelOff h γ t) w)) {jc : ℤ} (hsh : sh = n * jc)
  (hw : q * jc + t' ≠ 0)
include hp hoff hs hs' hP hj hends hUU hcov hmeet hS hN hχ hd ht₀ hjt hdom hknot hg hfree hsh hw

/-- **The face of a saddle between loops.** It lies beside both arcs of the saddle and no other,
and a class between them that conjugates their runs has a simple foot in it. -/
theorem exists_loopFace {k : ℤ} (hne : cc k 0 ≠ cc (k + 1 : ℤ) 0)
    (L : Path (hp.base k) (hp.base (k + 1)))
    (hL : ∀ (e : hp.base k = hp.base (k + (1 : ℕ) * sh))
      (e' : hp.base (k + 1) = hp.base (k + 1 + (1 : ℕ) * sh)),
      ((L.trans ((hp.run (k + 1) 1).cast rfl e')).trans L.symm).Homotopic
        ((hp.run k 1).cast rfl e))
    (u : C(LevelOff h γ t, Circle))
    (hu : ∀ i ∈ ({k, k + 1} : Set ℤ), ∀ e : hp.base i = hp.base (i + (1 : ℕ) * sh),
      IsUnit (Multiplicative.toAdd (loopDegree (hp.base i) u
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run i 1).cast rfl e))))))
    (hu₀ : ∀ i : ℤ, (i : ZMod n) ≠ k → (i : ZMod n) ≠ (k + 1 : ℤ) →
      ∀ e : hp.base i = hp.base (i + (1 : ℕ) * sh),
      loopDegree (hp.base i) u
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run i 1).cast rfl e))) = 1) :
    ∃ y : S, IsAdjacentFace j Φ b k (connectedComponentIn (graph P cc)ᶜ y) ∧
      IsAdjacentFace j Φ b (k + 1) (connectedComponentIn (graph P cc)ᶜ y) ∧
      (∀ i : ℤ, IsAdjacentFace j Φ b i (connectedComponentIn (graph P cc)ᶜ y) →
        (i : ZMod n) = k ∨ (i : ZMod n) = (k + 1 : ℤ)) ∧
      ∃ x : Path (hp.corner k) (hp.corner (k + 1)), Injective x ∧
        (∀ s : I, 0 < s → s < 1 →
          ∃ z ∈ connectedComponentIn (graph P cc)ᶜ y, (x s : M) = levelProj h Θ t (j z)) ∧
        IsHomotopicOff {z : {y : M // h y = t} | (z : M) ∈ range γ}
          (((hp.germ k).trans (L.map continuous_subtype_val)).trans (hp.germ (k + 1)).symm) x := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hC : ∀ x : S, ∃ φ : OpenPartialHomeomorph S ℂ, x ∈ φ.source := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, mem_chart_source _ x⟩
  have hsh0 : ((sh : ℤ) : ZMod n) = 0 := by simp [hsh]
  have hloop : ∀ i : ℤ, ((i + sh : ℤ) : ZMod n) = i := fun i => by
    rw [Int.cast_add, hsh0, add_zero]
  have he : ∀ i : ℤ, hp.base i = hp.base (i + (1 : ℕ) * sh) := fun i =>
    hp.base_eq_of_shift hoff (i := jc * q) (by
      rw [hsh, Nat.cast_one, one_mul, mul_comm (n : ℤ), hs.period_mul])
  obtain ⟨y, hyG, hyk⟩ := hs.exists_isAdjacentFace hP hj hends k
  set F := connectedComponentIn (graph P cc)ᶜ y
  obtain ⟨hFo, hFc, -, hFn⟩ := face_isOpen_not_isCompact hmeet hyG
  have : NoncompactSpace ↥F :=
    not_compactSpace_iff.1 fun hh => hFn (isCompact_iff_compactSpace.2 hh)
  obtain ⟨⟨N', hN'⟩, -⟩ := hP.eulerCharacteristic_compl hN
  have hFN : IsHomologyFinite ↥F N' := isHomologyFinite_face isClosed_graph hN' _
  have hFG : F ⊆ (graph P cc)ᶜ := connectedComponentIn_subset _ _
  have hFk : ∀ z ∈ F, j z ∉ range γ := fun z hz hm => hFG hz (hknot z hm)
  have hside : ∀ z ∈ graph P cc, ∀ᶠ w in 𝓝 z, w ∈ F → j w ∈ U :=
    hs'.eventually_mem_of_forall_not_isAdjacentFace hP hj hends hs.isOpen hUU.symm
      (fun z hz => (hcov z hz).mono fun w hw' => hw'.imp_left Or.symm) fun i hi => by
        have := (hd i i y y hi hi).1
        rw [hχ k y hyk] at this
        exact zero_ne_one this
  -- the arcs beside the face wind alike
  have hdeg : ∀ i : ℤ, IsAdjacentFace j Φ b i F → (i : ZMod n) = k ∨
      (i : ZMod n) = (k + 1 : ℤ) := fun i hi => by
    by_contra! hne'
    obtain ⟨Q, Lc, hQ, -, hLc, hLc0, hLco⟩ :=
      hs.exists_halfCollar hP hj hends hC (hloop k) hyk
    obtain ⟨Q', Lc', hQ', -, hLc', hLc0', hLco'⟩ :=
      hs.exists_halfCollar hP hj hends hC (hloop i) hi
    have h1 := hu k (Or.inl rfl) (he k)
    rw [hp.loopDegree_run_eq hoff hs ht₀ hjt hdom hg hfree hFo hFc.isPreconnected hFG hFk hFN
      (hχ k y hyk) hsh hw hQ hQ' hLc hLc0 hLco hLc' hLc0' hLco' (he k) (he i) u,
      hu₀ i hne'.1 hne'.2 (he i)] at h1
    exact not_isUnit_zero h1
  obtain ⟨k', hk', hk'ne⟩ :=
    hs.exists_isAdjacentFace_ne hP hj hends hS (hloop k) hyk hside (hχ k y hyk)
  have hyk1 : IsAdjacentFace j Φ b (k + 1) F := by
    obtain ⟨a, ha⟩ :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1 ((hdeg k' hk').resolve_left hk'ne)
    have := hs.isAdjacentFace_cycle hP hj hends hk' 0 a
    rwa [show k' + 0 * sh + a * (n : ℤ) = k + 1 by linear_combination -ha] at this
  obtain ⟨Q, Lc, hQ, hQ0, hLc, hLc0, hLco⟩ :=
    hs.exists_halfCollar hP hj hends hC (hloop k) hyk
  obtain ⟨Q', Lc', hQ', hQ0', hLc', hLc0', hLco'⟩ :=
    hs.exists_halfCollar hP hj hends hC (hloop (k + 1)) hyk1
  have hdisj : ∀ x x', Q (x, 0) ≠ Q' (x', 0) := fun x x' => by
    rw [hQ0, hQ0']
    exact closedArc_disjoint hP hne x x'
  exact ⟨y, hyk, hyk1, hdeg, hp.exists_twistFoot hoff hs hj ht₀ hjt hdom hg hfree hFo
    hFc.isPreconnected hFG hFk hFN (hχ k y hyk) hsh hw hQ hQ' hdisj hLc hLc0 hLco hLc' hLc0'
    hLco' (he k) (he (k + 1)) L (hL _ _) u (hu k (Or.inl rfl) (he k))⟩

/-- **The simple closed foot of two saddles between loops.** -/
theorem exists_loopFoot {k l : ℤ} (hn : 3 ≤ n) (hkl : (l : ZMod n) ≠ k)
    (hck : cc k 0 ≠ cc (k + 1 : ℤ) 0) (hcl : cc l 0 ≠ cc (l + 1 : ℤ) 0)
    (hc : hp.corner (k + 1) = hp.corner l)
    (L : Path (hp.base k) (hp.base (k + 1)))
    (hL : ∀ (e : hp.base k = hp.base (k + (1 : ℕ) * sh))
      (e' : hp.base (k + 1) = hp.base (k + 1 + (1 : ℕ) * sh)),
      ((L.trans ((hp.run (k + 1) 1).cast rfl e')).trans L.symm).Homotopic
        ((hp.run k 1).cast rfl e))
    (u : C(LevelOff h γ t, Circle))
    (hu : ∀ i ∈ ({k, k + 1} : Set ℤ), ∀ e : hp.base i = hp.base (i + (1 : ℕ) * sh),
      IsUnit (Multiplicative.toAdd (loopDegree (hp.base i) u
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run i 1).cast rfl e))))))
    (hu₀ : ∀ i : ℤ, (i : ZMod n) ≠ k → (i : ZMod n) ≠ (k + 1 : ℤ) →
      ∀ e : hp.base i = hp.base (i + (1 : ℕ) * sh),
      loopDegree (hp.base i) u
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run i 1).cast rfl e))) = 1)
    (H : Path (hp.base l) (hp.base (l + 1)))
    (hH : ∀ (e : hp.base l = hp.base (l + (1 : ℕ) * sh))
      (e' : hp.base (l + 1) = hp.base (l + 1 + (1 : ℕ) * sh)),
      ((H.trans ((hp.run (l + 1) 1).cast rfl e')).trans H.symm).Homotopic
        ((hp.run l 1).cast rfl e))
    (v : C(LevelOff h γ t, Circle))
    (hv : ∀ i ∈ ({l, l + 1} : Set ℤ), ∀ e : hp.base i = hp.base (i + (1 : ℕ) * sh),
      IsUnit (Multiplicative.toAdd (loopDegree (hp.base i) v
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run i 1).cast rfl e))))))
    (hv₀ : ∀ i : ℤ, (i : ZMod n) ≠ l → (i : ZMod n) ≠ (l + 1 : ℤ) →
      ∀ e : hp.base i = hp.base (i + (1 : ℕ) * sh),
      loopDegree (hp.base i) v
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run i 1).cast rfl e))) = 1) :
    ∃ (x : Path (hp.corner k) (hp.corner (k + 1))) (y : Path (hp.corner l) (hp.corner (l + 1))),
      IsSimplePath (x.trans (y.cast hc rfl)) ∧
      IsHomotopicOff {z : {y : M // h y = t} | (z : M) ∈ range γ}
        (((hp.germ k).trans (L.map continuous_subtype_val)).trans (hp.germ (k + 1)).symm) x ∧
      IsHomotopicOff {z : {y : M // h y = t} | (z : M) ∈ range γ}
        (((hp.germ l).trans (H.map continuous_subtype_val)).trans (hp.germ (l + 1)).symm) y := by
  obtain ⟨y₁, h₁, h₁', honly, x, hx, hxF, hxL⟩ := hp.exists_loopFace hoff hs hs' hP hj hends hUU
    hcov hmeet hS hN hχ hd ht₀ hjt hdom hknot hg hfree hsh hw hck L hL u hu hu₀
  obtain ⟨y₂, h₂, h₂', -, y, hy, hyF, hyH⟩ := hp.exists_loopFace hoff hs hs' hP hj hends hUU
    hcov hmeet hS hN hχ hd ht₀ hjt hdom hknot hg hfree hsh hw hcl H hH v hv hv₀
  refine ⟨x, y, ?_, hxL, hyH⟩
  -- the faces are different
  have hne : connectedComponentIn (graph P cc)ᶜ y₁ ≠ connectedComponentIn (graph P cc)ᶜ y₂ := by
    intro he
    have hl := (honly l (he ▸ h₂)).resolve_left hkl
    rcases honly (l + 1) (he ▸ h₂') with hl' | hl' <;>
      rw [Int.cast_add, hl] at hl' <;>
      simp only [Int.cast_add, Int.cast_one] at hl'
    · have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination hl'
      exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h2)) (by omega)
    · have h1 : ((1 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination hl'
      exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h1)) (by omega)
  have hπ : ∀ z z', levelProj h Θ t (j z) = levelProj h Θ t (j z') → z = z' := fun z z' he => by
    have hI : ∀ w, h (j w) ∈ Icc c d := fun w => (hjt w).symm ▸ ht₀
    refine hj.injective ?_
    have := congrArg (levelProj h Θ t₀) he
    rwa [hp.flow.levelProj_levelProj hp.level (hI z), hp.flow.levelProj_levelProj hp.level (hI z'),
      levelProj_of_eq hp.flow.map_zero (hjt z), levelProj_of_eq hp.flow.map_zero (hjt z')] at this
  have hin : ∀ {i i' : ℤ} {y₀ : S} {x : Path (hp.corner i) (hp.corner i')},
      (∀ s : I, 0 < s → s < 1 → ∃ z ∈ connectedComponentIn (graph P cc)ᶜ y₀,
        (x s : M) = levelProj h Θ t (j z)) →
      ∀ s : I, (s = 0 ∧ (x s : M) = levelProj h Θ t (j (cc i 0))) ∨
        (s = 1 ∧ (x s : M) = levelProj h Θ t (j (cc i' 0))) ∨
        ∃ z ∈ connectedComponentIn (graph P cc)ᶜ y₀, (x s : M) = levelProj h Θ t (j z) := by
    intro i i' y₀ x hx s
    rcases eq_or_ne s 0 with rfl | h0
    · exact Or.inl ⟨rfl, by rw [x.source, hp.coe_corner hs]⟩
    rcases eq_or_ne s 1 with rfl | h1
    · exact Or.inr (Or.inl ⟨rfl, by rw [x.target, hp.coe_corner hs]⟩)
    · exact Or.inr (Or.inr (hx s (unitInterval.pos_iff_ne_zero.2 h0)
        (unitInterval.lt_one_iff_ne_one.2 h1)))
  have hv' : ∀ {i : ℤ} {y₀ z : S}, z ∈ connectedComponentIn (graph P cc)ᶜ y₀ → cc i 0 ≠ z :=
    fun hz he => connectedComponentIn_subset _ _ hz (he ▸ Or.inl (hP.ends _).1)
  have hjoin : cc (k + 1 : ℤ) 0 = cc l 0 := hπ _ _ (by
    rw [← hp.coe_corner hs, ← hp.coe_corner hs, hc])
  refine isSimplePath_trans hx hy fun s s' he => ?_
  replace he : (x s : M) = (y s' : M) := congrArg Subtype.val he
  rcases hin hxF s with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨z, hz, ha⟩ <;>
    rcases hin hyF s' with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨z', hz', hb⟩ <;>
    rw [ha, hb] at he <;> have he' := hπ _ _ he
  · exact absurd (he'.trans hjoin.symm) hck
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd he' (hv' hz')
  · exact Or.inl ⟨rfl, rfl⟩
  · exact absurd (hjoin.symm.trans he') hcl
  · exact absurd he' (hv' hz')
  · exact absurd he'.symm (hv' hz)
  · exact absurd he'.symm (hv' hz)
  · exact absurd ((connectedComponentIn_eq hz).trans (he' ▸ (connectedComponentIn_eq hz').symm)) hne

end IsPushed

end Manifold3.SeifertIsotopy

end
