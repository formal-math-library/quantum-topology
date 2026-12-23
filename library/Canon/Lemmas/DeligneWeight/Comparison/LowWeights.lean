/-
The Čech complexes of singular cochains are exact in negative weights.
-/
import Canon.Lemmas.DeligneWeight.Algebra.Cone
import Canon.Lemmas.DeligneWeight.Comparison.DirectImage
import Canon.Lemmas.DeligneWeight.Comparison.Singular
import Canon.Lemmas.Duality.SmallCochains

/-!
# Čech complexes of singular cochains in negative weights

Let `j : U → X` be a continuous map.  The Čech cochains on `X` with values in the singular cochains
of `U` have negative weight if their values at the points `x` vanish on the preimage of a
neighbourhood of these points.  They form an exact complex, by the theorem on small simplices.  So
up to quasi-isomorphism the filtration by the weights is bounded below.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.exists_cechD_eq`: the exactness.
* `FurtherNotions.DeligneWeight.LocalComplex.isAcyclicBelow_singular`: the exactness, for the canonical
  truncations.
-/

open AlgebraicTopology Set SingularSimplex Topology

noncomputable section

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u u' v

variable {U : Type u} [TopologicalSpace U] {G : Type v} [AddCommGroup G] {X : Type u'}
  [TopologicalSpace X] {j : U → X} {n m : ℤ}

/-- A closed singular cochain that vanishes on the preimages of neighbourhoods is the coboundary of
one that vanishes there. -/
theorem exists_singularD_eq (hj : Continuous j) {N : X → Set X} (hN : ∀ x, N x ∈ 𝓝 x)
    {a : ∀ q, singularCochain U G q} (ha : a ∈ singularDegree U G n)
    (h : ∀ x, a ∈ singularVanishing U G (j ⁻¹' N x)) (hd : singularD U G a = 0) :
    ∃ e ∈ singularDegree U G (n - 1), (∀ x, e ∈ singularVanishing U G (j ⁻¹' N x)) ∧
      singularD U G e = a := by
  classical
  have h𝒰 : ⋃ V ∈ range fun x => j ⁻¹' N x, interior V = univ := eq_univ_of_forall fun y =>
    mem_biUnion ⟨j y, rfl⟩ (mem_interior_iff_mem_nhds.2 (hj.continuousAt (hN _)))
  have hsmall (q : ℕ) : IsVanishingOnSmall (range fun x => j ⁻¹' N x) (a q) := by
    rintro σ ⟨_, ⟨x, rfl⟩, hσ⟩
    exact h x q σ fun t => hσ ⟨t, rfl⟩
  have h0 : a 0 = 0 := (exists_small_cochain_operators (R := ℤ) (A := G) h𝒰).2.1 _ (hsmall 0)
    (congrFun hd 1)
  by_cases hn : ∃ q : ℕ, (q : ℤ) + 1 = n
  · obtain ⟨q, rfl⟩ := hn
    obtain ⟨ζ, hζ, hdζ⟩ := (exists_small_cochain_operators (R := ℤ) (A := G) h𝒰).2.2 q _
      (hsmall (q + 1)) (congrFun hd (q + 2))
    refine ⟨Pi.single q ζ, fun p hp => Pi.single_eq_of_ne (fun h => hp (by omega)) _,
      fun x p => ?_, funext fun p => ?_⟩
    · rcases eq_or_ne p q with rfl | hp
      · rw [Pi.single_eq_same]
        exact fun σ hσ => hζ σ ⟨_, ⟨x, rfl⟩, range_subset_iff.2 hσ⟩
      · rw [Pi.single_eq_of_ne hp]
        exact isVanishingOn_zero p _
    · rcases p with _ | p
      · exact h0.symm
      · rw [singularD_succ]
        rcases eq_or_ne p q with rfl | hp
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hp, ha (p + 1) (by push_cast; omega), map_zero]
  · refine ⟨0, zero_mem _, fun _ => zero_mem _, ?_⟩
    rw [map_zero]
    funext p
    cases p with
    | zero => exact h0.symm
    | succ p => exact (ha (p + 1) fun h => hn ⟨p, by push_cast at h; exact h⟩).symm

open Classical in
/-- **The Čech cochains of negative weight are exact.** -/
theorem exists_cechD_eq (hj : Continuous j) {w : ((singular U G).pushforward j).Cech}
    (hw : w ∈ ((singular U G).pushforward j).cechStep n (-1))
    (hd : ((singular U G).pushforward j).cechD w = 0) :
    ∃ u ∈ ((singular U G).pushforward j).cechStep (n - 1) (-1),
      ((singular U G).pushforward j).cechD u = w := by
  have hmem {V : Set X} {n : ℤ} {a : ∀ q, singularCochain U G q} :
      a ∈ ((singular U G).pushforward j).P V n (-1) ↔
        a ∈ singularDegree U G n ∧ a ∈ singularVanishing U G (j ⁻¹' V) :=
    mem_singular.trans (and_congr_right fun _ => ⟨fun h => h (by decide), fun h _ => h⟩)
  have hface {w : ((singular U G).pushforward j).Cech}
      (hd : ((singular U G).pushforward j).cechD w = 0) {b : ℕ} (hb : w (b + 1) = 0) (y : X)
      (x : Fin (b + 1) → X) : w b x = tupleFace (fun t => w b (Fin.cons y t)) x := by
    have h := congrFun (congrFun hd (b + 1)) (Fin.cons y x : Fin (b + 2) → X)
    rw [cechD_apply, hb, Pi.zero_apply, map_zero, smul_zero, zero_add] at h
    exact sub_eq_zero.1 ((tupleFace_cons (w b) y x).symm.trans h)
  -- induction on the highest Čech degree
  have key (B : ℕ) {w : ((singular U G).pushforward j).Cech}
      (hw : w ∈ ((singular U G).pushforward j).cechStep n (-1))
      (hd : ((singular U G).pushforward j).cechD w = 0) (hB : ∀ b > B, w b = 0) :
      ∃ u ∈ ((singular U G).pushforward j).cechStep (n - 1) (-1),
        ((singular U G).pushforward j).cechD u = w := by
    induction B generalizing w with
    | zero =>
      obtain ⟨N, hN, h⟩ := hw
      cases isEmpty_or_nonempty X with
      | inl hX => exact ⟨0, zero_mem _, funext fun _ => funext fun x => (hX.false (x 0)).elim⟩
      | inr hX =>
        obtain ⟨x₀⟩ := hX
        have hw₀ (x : Fin 1 → X) : w 0 x = w 0 fun _ => x₀ := by
          rw [hface hd (hB 1 one_pos) x₀ x, tupleFace, Fin.sum_univ_one, Fin.val_zero, pow_zero,
            one_smul]
          exact congrArg (w 0) (funext fun i => Fin.cases rfl (fun k => k.elim0) i)
        obtain ⟨e, he, heN, hde⟩ := exists_singularD_eq hj hN (n := n)
          (by simpa using (hmem.1 (h 0 fun _ => x₀)).1) (fun x => by
            rw [← hw₀ fun _ => x]
            exact fun q => ((hmem.1 (h 0 fun _ => x)).2 q).mono fun _ h => mem_iInter.2 fun _ => h)
          (by
            simpa [cechD_apply] using congrFun (congrFun hd 0) fun _ => x₀)
        refine ⟨((singular U G).pushforward j).cechConst e, ⟨N, hN, fun b x => ?_⟩, ?_⟩
        · rcases b with _ | b
          · rw [Nat.cast_zero, sub_zero]
            exact hmem.2 ⟨he, fun q => (heN (x 0) q).mono fun _ h => mem_iInter.1 h 0⟩
          · exact zero_mem _
        · rw [cechD_cechConst]
          funext b x
          rcases b with _ | b
          · exact hde.trans (hw₀ x).symm
          · exact (congrFun (hB (b + 1) b.succ_pos) x).symm
    | succ B ih =>
      obtain ⟨N, hN, h⟩ := id hw
      let y {q : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of U)).obj (.op (.mk q))) : X :=
        if h : ∃ x, ∀ t, toMap σ t ∈ j ⁻¹' N x then h.choose else j (toMap σ (stdSimplex.vertex 0))
      let u : ((singular U G).pushforward j).Cech :=
        Pi.single B fun x q σ => w (B + 1) (Fin.cons (y σ) x) q σ
      have hu : u ∈ ((singular U G).pushforward j).cechStep (n - 1) (-1) := by
        refine ⟨N, hN, fun b x => ?_⟩
        rcases eq_or_ne b B with rfl | hb
        · simp only [u, Pi.single_eq_same]
          refine hmem.2 ⟨fun q hq => funext fun σ => ?_, fun q σ hσ => ?_⟩
          · exact congrFun ((hmem.1 (h (b + 1) (Fin.cons (y σ) x))).1 q (by grind)) σ
          · have hσ' : ∃ x, ∀ t, toMap σ t ∈ j ⁻¹' N x := ⟨x 0, fun t => mem_iInter.1 (hσ t) 0⟩
            have hy : y σ = hσ'.choose := dif_pos hσ'
            refine (hmem.1 (h (b + 1) (Fin.cons (y σ) x))).2 q σ fun t => mem_iInter.2 fun i =>
              Fin.cases ?_ (fun k => mem_iInter.1 (hσ t) k) i
            rw [hy]
            exact hσ'.choose_spec t
        · simp only [u, Pi.single_eq_of_ne hb]
          exact zero_mem _
      have hdu (b : ℕ) (hb : b > B) : ((singular U G).pushforward j).cechD u b = w b := by
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hb)
        funext x
        have h1 : u (b + 1) = 0 := Pi.single_eq_of_ne (by omega) _
        rw [cechD_apply, h1, Pi.zero_apply, map_zero, smul_zero, zero_add]
        rcases eq_or_ne b B with rfl | hb'
        · funext q σ
          rw [hface hd (hB (b + 2) (by omega)) (y σ) x, cechFace_succ, tupleFace]
          simp only [u, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply]
        · have h2 : u b = 0 := Pi.single_eq_of_ne hb' _
          rw [cechFace_succ, h2, hB (b + 1) (by omega)]
          simp
      obtain ⟨v, hv, hdv⟩ := ih (w := w - ((singular U G).pushforward j).cechD u)
        (sub_mem hw (by simpa using cechD_mem hu)) (by rw [map_sub, hd, cechD_cechD, sub_zero])
        fun b hb => sub_eq_zero.2 (hdu b hb).symm
      exact ⟨u + v, add_mem hu hv, by rw [map_add, hdv, add_sub_cancel]⟩
  obtain ⟨N, hN, h⟩ := id hw
  refine key n.toNat hw hd fun b hb => funext fun x => funext fun q => ?_
  exact (hmem.1 (h b x)).1 q (by omega)

/-- The canonical truncations to negative degrees consist of the cochains that vanish. -/
theorem mem_truncate_singular_of_neg (hm : m < 0) {V : Set U} {a : ∀ q, singularCochain U G q} :
    a ∈ (singular U G).truncate.P V n m ↔ a ∈ (singular U G).P V n (-1) := by
  refine ⟨fun ha => ?_, mem_truncate_of_vanish⟩
  rcases lt_or_ge m n with h | h
  · exact ha.2.1 h
  · have h0 : a = 0 := funext fun q => (mem_singular.1 ha.1).1 q (by omega)
    rw [h0]
    exact zero_mem _

/-- **The Čech complex of the singular cochains is exact in negative weights.** -/
theorem isAcyclicBelow_singular (hj : Continuous j) :
    ((singular U G).pushforward j).truncate.cechComplex.IsAcyclicBelow := by
  refine ⟨-1, fun m hm n w ⟨N, hN, hw⟩ hd => ?_⟩
  obtain ⟨u, ⟨N', hN', hu⟩, hdu⟩ := exists_cechD_eq hj (w := w) ⟨N, hN, fun b x =>
    (mem_truncate_singular_of_neg (by omega)).1 (hw b x)⟩ hd
  exact ⟨u, ⟨N', hN', fun b x => (mem_truncate_singular_of_neg (by omega)).2 (hu b x)⟩, hdu⟩

end FurtherNotions.DeligneWeight.LocalComplex

end
