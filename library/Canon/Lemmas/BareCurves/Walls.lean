/-
The sum over the solutions of a perturbation near a wall, from those of its branches.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Index
import Canon.Lemmas.BareCurves.UniqueWeight
import Canon.Lemmas.FurtherProofs.SkeinCount.SignComp

/-!
# Sums near a wall

Near a wall a perturbation is a mean of almost complex structures of the target.  If for each of
them the signed sum of a function over the curves near the wall does not depend on the time, then so
does the weighted sum over the solutions of the perturbation.

## Main definitions

* `BareCurves.isomorphism`: isomorphic bare maps are equivalent.
* `BareCurves.HasSignedSum`: the signed sum over the curves of a path of almost complex structures.

## Main results

* `BareCurves.hasSumNear_of_hasSignedSum`: the sum near a wall.
* `BareCurves.hasSignedSum_of_pair`: the signed sum near a node.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Lists

variable {X : Type} [TopologicalSpace X] {L : Set X}

variable (L) in
/-- Isomorphic bare maps are equivalent. -/
def isomorphism : Setoid (BareMap L) where
  r := BareMap.IsIsomorphic
  iseqv :=
    { refl := fun _ => ⟨.refl _ _ _, BorderedRiemannSurface.isBiholomorphism_refl, rfl⟩
      symm := by
        rintro u v ⟨e, he, h⟩
        exact ⟨e.symm, he.symm, by
          rw [← h]
          exact funext fun q => congrArg v.toFun (e.apply_symm_apply q)⟩
      trans := by
        rintro u v w ⟨e, he, h⟩ ⟨e', he', h'⟩
        exact ⟨e.trans e', he.trans he', by rw [← h, ← h']; rfl⟩ }

/-- A set of bare maps of finitely many classes has a list. -/
theorem exists_isListFor {R : Set (BareMap L)}
    (hR : (Quotient.mk (isomorphism L) '' R).Finite) :
    ∃ (m : ℕ) (v : Fin m → BareMap L), IsListFor R v := by
  have := hR.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient.mk (isomorphism L) '' R)
  choose v hv hv' using fun k => (e.symm k).2
  refine ⟨m, v, hv, fun w hw => ⟨e ⟨_, mem_image_of_mem _ hw⟩, ?_, fun k hk => ?_⟩⟩
  · refine Quotient.exact (s := isomorphism L) ?_
    rw [hv', e.symm_apply_apply]
  · rw [← e.symm_apply_eq]
    refine Subtype.ext ?_
    rw [← hv' k]
    exact (Quotient.sound (s := isomorphism L) hk).symm

open Classical in
/-- A sum over a list of `R'` as a sum over a list of `R`, if `R'` contains the members of `R` with
the property `p`, and all others count zero. -/
theorem IsListFor.exists_sum_ite_eq {R R' : Set (BareMap L)} {m m' : ℕ} {v : Fin m → BareMap L}
    {v' : Fin m' → BareMap L} (hv : IsListFor R v) (hv' : IsListFor R' v') {p : BareMap L → Prop}
    (hp : ∀ u w, u.IsIsomorphic w → p u → p w) (hR : ∀ u ∈ R, p u → u ∈ R') {T : BareMap L → ℚ}
    (hT : ∀ u ∈ R, p u → ∀ w, u.IsIsomorphic w → T u = T w)
    (hR' : ∀ u ∈ R', p u ∧ (u ∉ R → T u = 0))
    (ε : Fin m' → ℤˣ) :
    ∃ ε' : Fin m → ℤˣ, (∀ k, p (v k) → ∃ l, (v k).IsIsomorphic (v' l) ∧ ε' k = ε l) ∧
      ∑ k, (if p (v k) then (ε' k : ℤ) * T (v k) else 0) = ∑ j, (ε j : ℤ) * T (v' j) := by
  have h (k) (hk : p (v k)) : ∃ l, (v k).IsIsomorphic (v' l) :=
    (hv'.2 _ (hR _ (hv.1 k) hk)).exists
  obtain hm | hm := isEmpty_or_nonempty (Fin m')
  · refine ⟨1, fun k hk => (hm.false (h k hk).choose).elim, ?_⟩
    rw [Finset.univ_eq_empty (α := Fin m'), Finset.sum_empty]
    exact Finset.sum_eq_zero fun k _ => if_neg fun hk => hm.false (h k hk).choose
  choose! l hl using h
  refine ⟨fun k => ε (l k), fun k hk => ⟨_, hl k hk, rfl⟩, ?_⟩
  rw [← Finset.sum_filter]
  refine Finset.sum_of_injOn l (fun k hk k' hk' hkk => ?_)
    (fun k _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun j _ hj => ?_) fun k hk => ?_
  · rw [Finset.coe_filter_univ] at hk hk'
    refine (hv.2 _ (hv.1 k)).unique ((isomorphism L).refl _) ?_
    have h1 := hl k' hk'
    rw [← hkk] at h1
    exact (isomorphism L).trans (hl k hk) ((isomorphism L).symm h1)
  · have h1 := hR' _ (hv'.1 j)
    by_cases h2 : v' j ∈ R
    · obtain ⟨k, hk, -⟩ := hv.2 _ h2
      refine absurd ⟨k, ?_, ?_⟩ hj
      · simpa using hp _ _ hk h1.1
      · exact (hv'.2 _ (hv'.1 j)).unique ((isomorphism L).trans hk (hl k (hp _ _ hk h1.1)))
          ((isomorphism L).refl _)
    · rw [h1.2 h2, mul_zero]
  · have hk : p (v k) := by simpa using hk
    rw [hT _ (hv.1 k) hk _ (hl k hk)]

end Lists

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (σ : ℝ → SymplecticForm 𝓘(ℝ, E) X)
  (J : ℝ → EndoField E X)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  (closes : C(Circle, OrientedFrameBundle o) → Prop)

/-- At the times near `t` but for `t` itself the curves near `u` for the structures `J'` are cut out
transversally, and **the sum** of the values of `T` at them, with their signs, is `x`. -/
def HasSignedSum (J' : ℝ → EndoField E X) (T : ℝ × BareMap (range i) → ℚ) (t : ℝ)
    (u : BareMap (range i)) (x : ℚ) : Prop :=
  ∃ F₀ ∈ nearbyAt σ J t u, ∀ F ∈ nearbyAt σ J t u, F ⊆ F₀ → ∀ᶠ s in 𝓝[≠] t,
    ∃ (m : ℕ) (v : Fin m → BareMap (range i)) (ε : Fin m → ℤˣ),
      IsListFor {v | v.IsHolomorphic (fun _ => J' s) ∧ (s, v) ∈ F} v ∧
      (∀ k, HasSignFor (J' s) i closes (v k).toFun (ε k)) ∧
      ∑ k, (ε k : ℤ) * T (s, v k) = x

variable {σ J closes} {J₀ : ℝ → EndoField E X} {Γ : Family σ J J₀ (range i)} {t : ℝ}
  {u : BareMap (range i)} {J' : Fin Γ.number → ℝ → EndoField E X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ}
  {T : ℝ × BareMap (range i) → ℚ}

open Classical in
/-- **The sum near a wall** is the mean of the sums for the branches.  By `hbranch` a map near `u`
solves no other branches than `u`, up to order, and by `hclass` it has a class in `𝒜`. -/
theorem hasSumNear_of_hasSignedSum (hΓ : Γ.IsFrozenNear t u J')
    (hbranch : ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, ∀ π : Equiv.Perm (Fin Γ.number),
      (∀ k, u.IsHolomorphic (Γ.branch t u k) →
        ∀ p, Γ.branch q.1 q.2 (π k) p (q.2.toFun p) = J' k q.1 (q.2.toFun p)) →
      ∀ j, q.2.IsHolomorphic (Γ.branch q.1 q.2 j) → u.IsHolomorphic (Γ.branch t u (π.symm j)))
    (hclass : ∀ᶠ q in nearbyAt σ J t u, ∃ A ∈ 𝒜, HasClass (range i) q.2.toFun A)
    (hnear : near (Γ.solutions 𝒜 n) t u ≤ nearbyAt σ J t u)
    (hT : ∀ s v, eulerCharacteristic v.carrier < n → T (s, v) = 0)
    (hT' : ∀ᶠ q in nearbyAt σ J t u, q.1 ≠ t → ∀ k, u.IsHolomorphic (Γ.branch t u k) →
      q.2.IsHolomorphic (fun _ => J' k q.1) → ∀ v, q.2.IsIsomorphic v → T q = T (q.1, v))
    {x : Fin Γ.number → ℚ}
    (hx : ∀ k, u.IsHolomorphic (Γ.branch t u k) → HasSignedSum σ J closes (J' k) T t u (x k)) :
    HasSumNear (Γ.solutions 𝒜 n) (HasWeight closes Γ) T t u
      ((∑ k, if u.IsHolomorphic (Γ.branch t u k) then x k else 0) / Γ.number) := by
  obtain ⟨hJ', O, hO, hO', hπ'⟩ := hΓ
  choose! π hπ' using hπ'
  have hπ {q} (hq : q ∈ O) (k) (hk : u.IsHolomorphic (Γ.branch t u k)) (p) :
      Γ.branch q.1 q.2 (π q k) p (q.2.toFun p) = J' k q.1 (q.2.toFun p) :=
    hπ' q hq k hk p _ mem_connectedComponent
  choose! F₀ hF₀ hF₀' using hx
  have hOn : O ∈ nearbyAt σ J t u := mem_iSup.2 fun P => mem_map.2 (hO' _ hO P)
  have hall : (⋂ k, {q | u.IsHolomorphic (Γ.branch t u k) → q ∈ F₀ k}) ∈ nearbyAt σ J t u :=
    (iInter_mem).2 fun k => by
      by_cases hk : u.IsHolomorphic (Γ.branch t u k)
      · exact mem_of_superset (hF₀ k hk) fun q hq _ => hq
      · exact mem_of_superset univ_mem fun q _ h => absurd h hk
  have hF₁ := inter_mem (inter_mem hOn hall) (hclass.and hT')
  refine ⟨_, inter_mem hbranch (hnear hF₁), fun F hF hFF => ?_⟩
  have hF' : {q : ℝ × BareMap (range i) | q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Γ.solutions 𝒜 n q.1 → q ∈ F} ∈
      nearbyAt σ J t u := by
    have h1 := mem_inf_principal.1 hF
    refine mem_iSup.2 fun P => mem_map.2 ?_
    have h2 := mem_map.1 (mem_iSup.1 h1 P)
    have h3 : 𝓝[Icc 0 1] t ×ˢ u.exactApproach P =
        (𝓝 t ×ˢ u.exactApproach P) ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ) := by
      rw [← prod_principal_principal, prod_inf_prod, principal_univ, inf_top_eq, nhdsWithin]
    rw [h3, mem_inf_principal] at h2
    exact mem_of_superset (Filter.prod_mono le_rfl inf_le_left h2) fun q hq hq' =>
      hq ⟨hq', mem_univ _⟩
  have hF₂ := inter_mem hF₁ hF'
  have hs : ∀ᶠ s in 𝓝[≠] t, ∀ k, u.IsHolomorphic (Γ.branch t u k) →
      ∃ (m : ℕ) (v : Fin m → BareMap (range i)) (ε : Fin m → ℤˣ),
        IsListFor {v | v.IsHolomorphic (fun _ => J' k s) ∧ (s, v) ∈ _} v ∧
        (∀ l, HasSignFor (J' k s) i closes (v l).toFun (ε l)) ∧ ∑ l, (ε l : ℤ) * T (s, v l) = x k :=
    eventually_all.2 fun k => by
      by_cases hk : u.IsHolomorphic (Γ.branch t u k)
      · exact (hF₀' k hk _ hF₂ fun q hq => mem_iInter.1 hq.1.1.2 k hk).mono fun s hs _ => hs
      · exact .of_forall fun s h => absurd h hk
  have hJs : ∀ᶠ s in 𝓝 t, ∀ k, u.IsHolomorphic (Γ.branch t u k) →
      ∀ᶠ s' in 𝓝 s, IsAlmostComplexStructure (J' k s') := eventually_all.2 fun k => by
    by_cases hk : u.IsHolomorphic (Γ.branch t u k)
    · exact (hJ' k hk).eventually_nhds.mono fun s hs _ => hs
    · exact .of_forall fun s h => absurd h hk
  filter_upwards [nhdsWithin_mono _ (fun s hs => hs.2) hs, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds hJs] with s hs hsI hJs
  choose! m v ε hv hε hsum using hs
  set F₂ : Set (ℝ × BareMap (range i)) :=
    _ ∩ {q | q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Γ.solutions 𝒜 n q.1 → q ∈ F}
  -- the branches near the wall
  have hfr {w : BareMap (range i)} (hw : (s, w) ∈ F₂) {k} (hk : u.IsHolomorphic (Γ.branch t u k)) :
      w.IsHolomorphic (Γ.branch s w (π (s, w) k)) ↔ w.IsHolomorphic fun _ => J' k s :=
    isHolomorphic_congr fun p => hπ hw.1.1.1 k hk p
  have hmem {w : BareMap (range i)} (hw : w ∈ Γ.solutions 𝒜 n s ∧ (s, w) ∈ F) : (s, w) ∈ F₂ :=
    ⟨(hFF hw.2).2, fun _ _ => hw.2⟩
  have hsym {w : BareMap (range i)} (hw : w ∈ Γ.solutions 𝒜 n s ∧ (s, w) ∈ F) {j}
      (hj : w.IsHolomorphic (Γ.branch s w j)) :
      u.IsHolomorphic (Γ.branch t u ((π (s, w)).symm j)) ∧
        w.IsHolomorphic fun _ => J' ((π (s, w)).symm j) s := by
    have h1 := (hFF hw.2).1 _ (fun k hk p => hπ (hmem hw).1.1.1 k hk p) j hj
    refine ⟨h1, (hfr (hmem hw) h1).1 ?_⟩
    rwa [Equiv.apply_symm_apply]
  have hR {k} (hk : u.IsHolomorphic (Γ.branch t u k)) {w : BareMap (range i)}
      (hw : w.IsHolomorphic (fun _ => J' k s) ∧ (s, w) ∈ F₂) :
      w ∉ {w | w ∈ Γ.solutions 𝒜 n s ∧ (s, w) ∈ F} → T (s, w) = 0 := fun h => by
    refine hT s w (not_le.1 fun hn => h ?_)
    have h1 : w ∈ Γ.solutions 𝒜 n s := ⟨⟨_, (hfr hw.2 hk).2 hw.1⟩, hn, hw.2.1.2.1⟩
    exact ⟨h1, hw.2.2 hsI.1 h1⟩
  -- a list of the solutions
  obtain ⟨N, w, hw⟩ := exists_isListFor (R := {w | w ∈ Γ.solutions 𝒜 n s ∧ (s, w) ∈ F}) <| by
    refine (finite_iUnion fun k => finite_iUnion fun hk : u.IsHolomorphic (Γ.branch t u k) =>
      finite_range fun l => Quotient.mk (isomorphism _) (v k hk l)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨j, hj⟩ := hw.1.1
    have h1 := hsym hw hj
    obtain ⟨l, hl, -⟩ := (hv _ h1.1).2 w ⟨h1.2, hmem hw⟩
    exact mem_iUnion₂.2 ⟨_, h1.1, l, (Quotient.sound hl).symm⟩
  have hiso (k) (hk : u.IsHolomorphic (Γ.branch t u k)) (w w' : BareMap (range i))
      (h : w.IsIsomorphic w') (hw : w.IsHolomorphic fun _ => J' k s) :
      w'.IsHolomorphic fun _ => J' k s := by
    obtain ⟨e, he, h⟩ := (isomorphism _).symm h
    exact hw.comp he h fun _ => (hJs k hk).self_of_nhds.comp_self
  have hε' (k) (hk : u.IsHolomorphic (Γ.branch t u k)) := hw.exists_sum_ite_eq (hv k hk) (hiso k hk)
    (fun w hw hw' => ⟨hw', hmem hw⟩) (fun w hw => (hmem hw).1.2.2 hsI.2 k hk)
    (fun w hw => ⟨hw.1, hR hk hw⟩) (ε k)
  choose! ε' hε₁ hε₂ using hε'
  refine ⟨N, w, _, hw, fun l => ⟨fun j => J' ((π (s, w l)).symm j),
    fun j => ε' ((π (s, w l)).symm j) l, ?_, (hw.1 l).1.1, fun j hj => ?_, rfl⟩, ?_⟩
  · exact ⟨fun j hj => hJs _ (hsym (hw.1 l) hj).1, O, (hmem (hw.1 l)).1.1.1, hO', fun q hq =>
      ⟨(π (s, w l)).symm.trans (π q), fun j hj => hπ' q hq _ (hsym (hw.1 l) hj).1⟩⟩
  · have h1 := hsym (hw.1 l) hj
    obtain ⟨l', ⟨e, he, h2⟩, h3⟩ := hε₁ _ h1.1 l h1.2
    show HasSignFor (J' _ s) i closes (w l).toFun (ε' _ l)
    rw [h3, ← h2]
    exact (hε _ h1.1 l').comp he
  · have h1 (l) : ((∑ᶠ (j) (_ : (w l).IsHolomorphic (Γ.branch s (w l) j)),
        ((ε' ((π (s, w l)).symm j) l : ℤˣ) : ℤ) : ℤ) : ℚ) =
        ∑ k, if u.IsHolomorphic (Γ.branch t u k) then
          (if (w l).IsHolomorphic (fun _ => J' k s) then ((ε' k l : ℤ) : ℚ) else 0) else 0 := by
      rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp (π (s, w l)),
        Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [finsum_eq_if, Equiv.symm_apply_apply]
      by_cases hk : u.IsHolomorphic (Γ.branch t u k)
      · simp only [hfr (hmem (hw.1 l)) hk, hk, if_true]
        split_ifs <;> simp
      · rw [if_neg hk, if_neg, Int.cast_zero]
        intro h
        have h2 := (hsym (hw.1 l) h).1
        rw [Equiv.symm_apply_apply] at h2
        exact hk h2
    simp_rw [h1, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine congrArg (· / (Γ.number : ℚ)) (Finset.sum_congr rfl fun k _ => ?_)
    split_ifs with hk
    · rw [← hsum k hk, ← hε₂ k hk]
      exact Finset.sum_congr rfl fun l _ => ite_zero_mul _ _ _
    · simp

/-- **The sum at a node**: at all times there is one curve `a s` near `u`, and on one side `Z` of
the time `t` there is a second one, `b s`, which makes up for the jump of `T (s, a s)`. -/
theorem hasSignedSum_of_pair {J' : ℝ → EndoField E X} {a b : ℝ → BareMap (range i)} {Z : Set ℝ}
    {ε ε' : ℤˣ} {y : ℚ}
    (ha : ∀ᶠ s in 𝓝[≠] t, (a s).IsHolomorphic (fun _ => J' s) ∧
      HasSignFor (J' s) i closes (a s).toFun ε)
    (ha' : Tendsto (fun s => (s, a s)) (𝓝[≠] t) (nearbyAt σ J t u))
    (hb : ∀ᶠ s in 𝓝[≠] t, s ∈ Z → (b s).IsHolomorphic (fun _ => J' s) ∧
      HasSignFor (J' s) i closes (b s).toFun ε' ∧ ¬ (b s).IsIsomorphic (a s))
    (hb' : Tendsto (fun s => (s, b s)) (𝓝[≠] t ⊓ 𝓟 Z) (nearbyAt σ J t u))
    (h : ∀ᶠ q in nearbyAt σ J t u, q.2.IsHolomorphic (fun _ => J' q.1) →
      q.2.IsIsomorphic (a q.1) ∨ q.1 ∈ Z ∧ q.2.IsIsomorphic (b q.1))
    (hT : ∀ᶠ s in 𝓝[≠] t, T (s, a s) = y ∧ s ∉ Z ∨
      s ∈ Z ∧ (ε : ℤ) * T (s, a s) + (ε' : ℤ) * T (s, b s) = (ε : ℤ) * y) :
    HasSignedSum σ J closes J' T t u ((ε : ℤ) * y) := by
  refine ⟨_, h, fun F hF hFF => ?_⟩
  filter_upwards [ha, ha'.eventually hF, hb, eventually_inf_principal.1 (hb'.eventually hF), hT]
    with s h1 h2 h3 h4 h5
  obtain ⟨h5, hs⟩ | ⟨hs, h5⟩ := h5
  · refine ⟨1, fun _ => a s, fun _ => ε, ⟨fun _ => ⟨h1.1, h2⟩, fun v hv => ⟨0, ?_, fun k _ =>
      Subsingleton.elim _ _⟩⟩, fun _ => h1.2, ?_⟩
    · exact (hFF hv.2 hv.1).resolve_right fun h => hs h.1
    · simp [h5]
  · have h6 : ¬ (a s).IsIsomorphic (b s) := fun h => (h3 hs).2.2 ((isomorphism _).symm h)
    refine ⟨2, ![a s, b s], ![ε, ε'], ⟨?_, fun v hv => ?_⟩, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      exact ⟨⟨h1.1, h2⟩, (h3 hs).1, h4 hs⟩
    · obtain h7 | ⟨-, h7⟩ := hFF hv.2 hv.1
      · refine ⟨0, h7, ?_⟩
        rw [Fin.forall_fin_two]
        exact ⟨fun _ => rfl, fun h => absurd ((isomorphism _).trans ((isomorphism _).symm h7) h) h6⟩
      · refine ⟨1, h7, ?_⟩
        rw [Fin.forall_fin_two]
        exact ⟨fun h => absurd ((isomorphism _).trans ((isomorphism _).symm h) h7) h6, fun _ => rfl⟩
    · rw [Fin.forall_fin_two]
      exact ⟨h1.2, (h3 hs).2.1⟩
    · rw [Fin.sum_univ_two]
      exact h5

end BareCurves
