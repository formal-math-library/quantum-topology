/-
Killing the degrees on the triangles off a tree.
-/
import Canon.Lemmas.EulerStructure.Vect.Carrier
import Canon.Lemmas.EulerStructure.Vect.Finger
import Canon.Lemmas.EulerStructure.Vect.Steps
import Canon.Lemmas.EulerStructure.Vect.TriangleDisc

/-!
# Killing degrees

The complement of the edges and the triangles off a tree of tetrahedra is connected, so a radial
zero in the root can be pushed through any of these triangles and back; this changes the degree on
the triangle by one and on no other.

## Main definitions and results

* `EulerVect.freeTriangles`: the triangles off the tree.
* `EulerVect.isPreconnected_compl_frame`: the complement is connected.
* `EulerVect.exists_faceDisc`: the framed disc of a triangle.
* `EulerVect.exists_push_degree_zero`: the degrees are killed by a push, a ball push relative to
  all zeros but one.
-/

open Set Metric Function Filter AbstractSimplicialComplex PoleDegree
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M}

open scoped Classical in
/-- The triangles which are the triangle of no tetrahedron towards the root. -/
def freeTriangles (T : TriangulationB M) (σ : Finset (Fin T.numVertices))
    (tri : Finset (Fin T.numVertices) → Finset (Fin T.numVertices)) :
    Finset (Finset (Fin T.numVertices)) :=
  Finset.univ.filter fun t =>
    t ∈ T.faces ∧ t.card = 3 ∧ ∀ r ∈ T.faces, r.card = 4 → r ≠ σ → tri r ≠ t

/-- The free triangles are triangles. -/
theorem mem_freeTriangles {σ : Finset (Fin T.numVertices)}
    {tri : Finset (Fin T.numVertices) → Finset (Fin T.numVertices)}
    {t : Finset (Fin T.numVertices)} :
    t ∈ freeTriangles T σ tri ↔
      t ∈ T.faces ∧ t.card = 3 ∧ ∀ r ∈ T.faces, r.card = 4 → r ≠ σ → tri r ≠ t := by
  classical
  simp [freeTriangles]

/-- Simplices of a pure triangulation have four vertices or fewer. -/
theorem IsPure.card_le (hp : IsPure T) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    s.card ≤ 4 := by
  obtain ⟨v, hv, -, hsv⟩ := hp s hs
  refine (Finset.card_le_card hsv).trans ?_
  rw [Finset.card_image_of_injective _ hv]
  rfl

variable [Nonempty M] {σ : Finset (Fin T.numVertices)}
  {rank : Finset (Fin T.numVertices) → ℕ}
  {tri : Finset (Fin T.numVertices) → Finset (Fin T.numVertices)}

/-- **Connectedness.**  Off the edges and the free triangles the space is connected. -/
theorem isPreconnected_compl_frame (hp : IsPure T) (hσ : σ ∈ T.faces ∧ σ.card = 4)
    (htree : ∀ s ∈ T.faces, s.card = 4 → s ≠ σ → tri s ⊆ s ∧ (tri s).card = 3 ∧
      ∃ s' ∈ T.faces, s'.card = 4 ∧ tri s ⊆ s' ∧ rank s' < rank s) :
    IsPreconnected
      {x : M | (carrier T x).card ≤ 2 ∨ carrier T x ∈ freeTriangles T σ tri}ᶜ := by
  classical
  set C := {x : M | (carrier T x).card ≤ 2 ∨ carrier T x ∈ freeTriangles T σ tri}ᶜ
  obtain ⟨x₀, hx₀⟩ := exists_carrier_eq (M := M) hσ.1
  have hfour : ∀ c : M, (carrier T c).card = 4 → c ∈ C := fun c hc h => by
    rcases h with h | h
    · omega
    · rw [(mem_freeTriangles.1 h).2.1] at hc
      omega
  have key : ∀ n, ∀ r ∈ T.faces, r.card = 4 → rank r = n → ∃ S ⊆ C, IsPreconnected S ∧ x₀ ∈ S ∧
      ∀ x, carrier T x = r ∨ (r ≠ σ ∧ carrier T x = tri r) → x ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro r hr hrc hn
      rcases eq_or_ne r σ with rfl | hrσ
      · refine ⟨{x | r ⊆ carrier T x ∧ carrier T x ⊆ r}, fun x hx => hfour x ?_,
          isPreconnected_setOf_carrier_between r hr, ⟨hx₀.ge, hx₀.le⟩, fun x hx => ?_⟩
        · rw [subset_antisymm hx.2 hx.1]
          exact hrc
        · rcases hx with h | ⟨h, -⟩
          · exact ⟨h.ge, h.le⟩
          · exact absurd rfl h
      obtain ⟨htr, htc, r', hr', hr'c, htr', hlt⟩ := htree r hr hrc hrσ
      obtain ⟨S, hSC, hS, hx₀S, hSr'⟩ := ih _ (hn ▸ hlt) r' hr' hr'c rfl
      set t := tri r with ht
      have htf : t ∈ T.faces := T.down_closed r hr t htr (Finset.card_pos.1 (by omega))
      obtain ⟨xt, hxt⟩ := exists_carrier_eq (M := M) htf
      obtain ⟨xr', hxr'⟩ := exists_carrier_eq (M := M) hr'
      have hsub : ∀ r'', r''.card = 4 → {x | t ⊆ carrier T x ∧ carrier T x ⊆ r''} ⊆ C := by
        intro r'' hr'' x hx
        have h3 := htc ▸ Finset.card_le_card hx.1
        rcases h3.lt_or_eq with h | h
        · exact hfour x (le_antisymm (hp.card_le (carrier_mem_faces x)) h)
        · rintro (h' | h')
          · omega
          · exact (mem_freeTriangles.1 h').2.2 r hr hrc hrσ
              (Finset.eq_of_subset_of_card_le hx.1 (htc ▸ h.ge))
      refine ⟨{x | t ⊆ carrier T x ∧ carrier T x ⊆ r} ∪
          ({x | t ⊆ carrier T x ∧ carrier T x ⊆ r'} ∪ S),
        union_subset (hsub r hrc) (union_subset (hsub r' hr'c) hSC), ?_, Or.inr (Or.inr hx₀S),
        fun x hx => Or.inl ?_⟩
      · refine (isPreconnected_setOf_carrier_between t hr).union' ?_
          ((isPreconnected_setOf_carrier_between t hr').union' ?_ hS)
        · exact ⟨xt, ⟨hxt.ge, hxt.le.trans htr⟩, Or.inl ⟨hxt.ge, hxt.le.trans htr'⟩⟩
        · exact ⟨xr', ⟨hxr'.symm ▸ htr', hxr'.le⟩, hSr' xr' (Or.inl hxr')⟩
      · rcases hx with h | ⟨-, h⟩
        · exact ⟨h.symm ▸ htr, h.le⟩
        · exact ⟨h.ge, h.le.trans htr⟩
  refine isPreconnected_of_forall x₀ fun x hx => ?_
  have h3 : 2 < (carrier T x).card := not_le.1 fun h => hx (Or.inl h)
  rcases (Nat.succ_le_of_lt h3).lt_or_eq with h | h
  · obtain ⟨S, hSC, hS, hx₀S, hSr⟩ :=
      key _ _ (carrier_mem_faces x) (le_antisymm (hp.card_le (carrier_mem_faces x)) h) rfl
    exact ⟨S, hSC, hx₀S, hSr x (Or.inl rfl), hS⟩
  · have hnot : carrier T x ∉ freeTriangles T σ tri := fun h' => hx (Or.inr h')
    rw [mem_freeTriangles] at hnot
    push Not at hnot
    obtain ⟨r, hr, hrc, hrσ, he⟩ := hnot (carrier_mem_faces x) h.symm
    obtain ⟨S, hSC, hS, hx₀S, hSr⟩ := key _ r hr hrc rfl
    exact ⟨S, hSC, hx₀S, hSr x (Or.inr ⟨hrσ, he.symm⟩), hS⟩

variable [T2Space M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : M → W}

omit [T2Space M] in
/-- Every triangle of a pure triangulation is a framed disc in which a given field without zeros
is the positive pole. -/
theorem exists_faceDisc (hι : IsImmersion E3 ι) (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hp : IsPure T)
    {t : Finset (Fin T.numVertices)} (ht : t ∈ T.faces) (htc : t.card = 3) {v : M → E3}
    (hv : Continuous fun x => ambient ι x (v x)) (hv0 : ∀ x, v x ≠ 0) :
    ∃ (d : FramedDisc ι) (P : E3 ≃L[ℝ] ℝ × ℂ),
      (∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
        a • (P (extChartAt 𝓘(ℝ, E3) (d.toFun 0) (d.toFun ζ) -
          extChartAt 𝓘(ℝ, E3) (d.toFun 0) (d.toFun 0))).2 + b • ζ ≠ 0) ∧
      d.toFun '' closedBall 0 1 = T.simplex t ∧
      (∀ ζ, ‖ζ‖ = 1 → ∃ i ∈ t, d.toFun ζ ∈ T.simplex (t.erase i)) ∧
      (∀ ζ, ‖ζ‖ < 1 → carrier T (d.toFun ζ) = t) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) 1, d.coord v ζ = (1, 0) := by
  classical
  obtain ⟨u, hu, huT, htu⟩ := hp t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 htc
  obtain ⟨e, heu, het⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a, b, c} : Finset (Fin T.numVertices)).card < (Finset.univ.image u).card by
      rw [htc, Finset.card_image_of_injective _ hu]; simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at het
  obtain ⟨hea, heb, hec⟩ := het
  set v' : Fin 4 → Fin T.numVertices := ![a, b, c, e]
  have hv' : Injective v' := fun i j h => by
    fin_cases i <;> fin_cases j <;>
      simp [v', hab, hac, hbc, hab.symm, hac.symm, hbc.symm, hea, heb, hec, Ne.symm hea,
        Ne.symm heb, Ne.symm hec] at h ⊢
  have hsub : Finset.univ.image v' ⊆ Finset.univ.image u := fun i hi => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    fin_cases j
    · exact htu (by simp [v'])
    · exact htu (by simp [v'])
    · exact htu (by simp [v'])
    · exact heu
  have hvT : Finset.univ.image v' ∈ T.complex.faces :=
    T.down_closed _ huT _ hsub (Finset.univ_nonempty.image _)
  obtain ⟨d, P, hcone, him, hrim, hpos, hcoord⟩ := exists_triangleDisc hι hT hv' hvT hv
    fun x _ => hv0 x
  refine ⟨d, P, hcone, him, hrim, fun ζ hζ => ?_, hcoord⟩
  refine subset_antisymm (mem_simplex_iff_carrier_subset.1
    ((him ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 hζ.le)) :
      d.toFun ζ ∈ T.simplex {v' 0, v' 1, v' 2})) fun i hi => ?_
  rw [mem_carrier_iff_pos]
  exact hpos ζ hζ _ (T.toHomeomorph.apply_symm_apply _) i hi

variable [CompactSpace M] {Z : Set M} {z : M} {v : M → E3}

/-- **Killing the degrees.**  A push fixing the zeros, which does not change the field on the
edges, makes all degrees on the free triangles vanish. -/
theorem exists_push_degree_zero (hι : IsImmersion E3 ι) (hp : IsPure T)
    (hσ : σ ∈ T.faces ∧ σ.card = 4)
    (htree : ∀ s ∈ T.faces, s.card = 4 → s ≠ σ → tri s ⊆ s ∧ (tri s).card = 3 ∧
      ∃ s' ∈ T.faces, s'.card = 4 ∧ tri s ⊆ s' ∧ rank s' < rank s)
    (hZ : Z.Finite) (hZσ : ∀ x ∈ Z, carrier T x = σ) (hz : z ∈ Z)
    (d : Finset (Fin T.numVertices) → FramedDisc ι)
    (Q : Finset (Fin T.numVertices) → E3 ≃L[ℝ] ℝ × ℂ)
    (hcone : ∀ t ∈ freeTriangles T σ tri, ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      0 < a + b → a • (Q t (extChartAt 𝓘(ℝ, E3) ((d t).toFun 0) ((d t).toFun ζ) -
        extChartAt 𝓘(ℝ, E3) ((d t).toFun 0) ((d t).toFun 0))).2 + b • ζ ≠ 0)
    (hdim : ∀ t ∈ freeTriangles T σ tri, (d t).toFun '' closedBall 0 1 = T.simplex t)
    (hdrim : ∀ t ∈ freeTriangles T σ tri, ∀ ζ, ‖ζ‖ = 1 →
      ∃ i ∈ t, (d t).toFun ζ ∈ T.simplex (t.erase i))
    (hdpos : ∀ t ∈ freeTriangles T σ tri, ∀ ζ, ‖ζ‖ < 1 → carrier T ((d t).toFun ζ) = t)
    (hdv : ∀ t ∈ freeTriangles T σ tri, ∀ ζ ∈ closedBall (0 : ℂ) 1, (d t).coord v ζ = (1, 0))
    {g : M → E3} (hg : Continuous fun x => ambient ι x (g x)) (hg0 : ∀ x ∉ Z, g x ≠ 0)
    (hgz : IsRadialZero g z) (hgv : EqOn g v {x | (carrier T x).card ≤ 2}) :
    ∃ k : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M, (∀ x ∈ Z, k x = x) ∧
      EqOn (push k g) v {x | (carrier T x).card ≤ 2} ∧
      (∀ t ∈ freeTriangles T σ tri, HasPoleDegree ((d t).coord (push k g)) 0) ∧
      IsBallPush (Z \ {z}) k := by
  classical
  set K := {x : M | (carrier T x).card ≤ 2 ∨ carrier T x ∈ freeTriangles T σ tri}
  have hKc : IsPreconnected Kᶜ := isPreconnected_compl_frame hp hσ htree
  have hK : IsClosed K := by
    refine isClosed_setOf_carrier_mem
      (P := {s | s.card ≤ 2 ∨ s ∈ freeTriangles T σ tri}) ?_
    rintro s (hs | hs) t hts -
    · exact Or.inl ((Finset.card_le_card hts).trans hs)
    · rcases (Finset.card_le_card hts).lt_or_eq with h | h
      · exact Or.inl (by rw [(mem_freeTriangles.1 hs).2.1] at h; omega)
      · exact Or.inr (Finset.eq_of_subset_of_card_le hts h.ge ▸ hs)
  have hKcard : ∀ x ∈ K, (carrier T x).card ≤ 3 := fun x hx => by
    rcases hx with h | h
    · omega
    · exact (mem_freeTriangles.1 h).2.1.le
  have hZK : Disjoint Z K := disjoint_left.2 fun x hx hxK => by
    have h := hKcard x hxK
    rw [hZσ x hx, hσ.2] at h
    omega
  have hsimp : ∀ t ∈ freeTriangles T σ tri, T.simplex t ⊆ K := fun t ht x hx => by
    have hs := mem_simplex_iff_carrier_subset.1 hx
    rcases (Finset.card_le_card hs).lt_or_eq with h | h
    · exact Or.inl (by rw [(mem_freeTriangles.1 ht).2.1] at h; omega)
    · exact Or.inr (Finset.eq_of_subset_of_card_le hs h.ge ▸ ht)
  have hcongr : ∀ (t : Finset (Fin T.numVertices)) (g₁ g₂ : M → E3) (n : ℤ),
      t ∈ freeTriangles T σ tri → EqOn g₂ g₁ (T.simplex t) →
      HasPoleDegree ((d t).coord g₁) n → HasPoleDegree ((d t).coord g₂) n := by
    intro t g₁ g₂ n ht he ⟨s, hs, hsx, hw⟩
    refine ⟨s, hs, fun ζ hζ => ?_, hw⟩
    rw [show (d t).coord g₂ ζ = (d t).coord g₁ ζ by
      rw [FramedDisc.coord, FramedDisc.coord, he (hdim t ht ▸ mem_image_of_mem _ hζ)]]
    exact hsx ζ hζ
  have hrimK : ∀ t ∈ freeTriangles T σ tri, ∀ (g₁ : M → E3),
      EqOn g₁ v {x | (carrier T x).card ≤ 2} → ∀ ζ, ‖ζ‖ = 1 → (d t).coord g₁ ζ = (1, 0) := by
    intro t ht g₁ he ζ hζ
    obtain ⟨i, hi, hx⟩ := hdrim t ht ζ hζ
    have h2 : (carrier T ((d t).toFun ζ)).card ≤ 2 :=
      (Finset.card_le_card (mem_simplex_iff_carrier_subset.1 hx)).trans
        (by rw [Finset.card_erase_of_mem hi, (mem_freeTriangles.1 ht).2.1])
    rw [FramedDisc.coord, he h2, ← FramedDisc.coord,
      hdv t ht ζ (mem_closedBall_zero_iff.2 hζ.le)]
  have hne : ∀ (g₁ : M → E3), (∀ x ∉ Z, g₁ x ≠ 0) →
      ∀ k : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M, (∀ x ∈ Z, k x = x) → ∀ x ∉ Z, push k g₁ x ≠ 0 := by
    intro g₁ h₁ k hk x hx h0
    rw [push_eq_zero_iff] at h0
    by_cases hm : k.symm x ∈ Z
    · have h2 := hk _ hm
      rw [k.apply_symm_apply] at h2
      exact hx (h2.symm ▸ hm)
    · exact h₁ _ hm h0
  have hrefl : ∀ g₁ : M → E3, push (Diffeomorph.refl 𝓘(ℝ, E3) M ∞) g₁ = g₁ := fun g₁ =>
    funext fun x => push_eq_of_eventually_eq_id _ _ (Eventually.of_forall fun _ => rfl)
  have single : ∀ t ∈ freeTriangles T σ tri, ∀ (m : ℕ) (g₁ : M → E3) (n : ℤ), n.natAbs = m →
      Continuous (fun x => ambient ι x (g₁ x)) → (∀ x ∉ Z, g₁ x ≠ 0) → IsRadialZero g₁ z →
      EqOn g₁ v {x | (carrier T x).card ≤ 2} → HasPoleDegree ((d t).coord g₁) n →
      ∃ k : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M, (∀ x ∈ Z, k x = x) ∧
        (∀ x ∈ K, carrier T x ≠ t → push k g₁ x = g₁ x) ∧
        HasPoleDegree ((d t).coord (push k g₁)) 0 ∧ IsBallPush (Z \ {z}) k := by
    intro t ht m
    induction m with
    | zero =>
      intro g₁ n hn _ _ _ _ hdeg
      obtain rfl := Int.natAbs_eq_zero.1 hn
      exact ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, fun x _ _ => by rw [hrefl],
        by rwa [hrefl], .refl⟩
    | succ m ih =>
      intro g₁ n hn h₁c h₁0 h₁z h₁v hdeg
      set s : ℤ := if 0 < n then -1 else 1 with hsdef
      have hs : s = 1 ∨ s = -1 := by rw [hsdef]; split_ifs <;> simp
      have hm : (n + s).natAbs = m := by rw [hsdef]; split_ifs <;> omega
      have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
      have hnear : ∀ᶠ x in 𝓝 ((d t).toFun 0), x ∈ K → x ∈ (d t).toFun '' closedBall 0 1 := by
        filter_upwards [(isOpen_setOf_subset_carrier t).mem_nhds
          (show (d t).toFun 0 ∈ {x | t ⊆ carrier T x} from
            (hdpos t ht 0 (by simp)).ge)] with x hx hxK
        rw [hdim t ht, mem_simplex_iff_carrier_subset]
        exact (Finset.eq_of_subset_of_card_le hx
          ((hKcard x hxK).trans (mem_freeTriangles.1 ht).2.1.ge)).ge
      obtain ⟨k, hkz, hkid, hkK, hkn, hkB⟩ := exists_finger hι (d t) (Q t) (hcone t ht) hK
        (hdim t ht ▸ hsimp t ht) hnear hKc h₁c hZ hZK h₁0 hz h₁z
        (disjoint_left.1 hZK hz) (fun h => h.2 rfl) hs fun θ => by
          rw [hrimK t ht g₁ h₁v _ (norm_rim θ)]
          simp [len]
      have hkZ : ∀ x ∈ Z, k x = x := fun x hx => by
        rcases eq_or_ne x z with rfl | hxz
        · exact hkz
        · exact (hkid x ⟨hx, hxz⟩).self_of_nhds
      have hkeep : ∀ x ∈ K, carrier T x ≠ t → push k g₁ x = g₁ x := fun x hxK hxt => by
        refine hkK x hxK fun ⟨ζ, hζ, hζx⟩ => hxt ?_
        rw [← hζx, hdpos t ht ζ (mem_ball_zero_iff.1 hζ)]
      have h₂v : EqOn (push k g₁) v {x | (carrier T x).card ≤ 2} :=
        fun x (hx : (carrier T x).card ≤ 2) => by
          rw [hkeep x (Or.inl hx) fun e => by rw [e, (mem_freeTriangles.1 ht).2.1] at hx; omega,
            h₁v hx]
      obtain ⟨l, hlZ, hlK, hl0, hlB⟩ := ih (push k g₁) (n + s) hm (continuous_push hι h₁c k)
        (hne g₁ h₁0 k hkZ) (hkz ▸ h₁z.push k) h₂v (hkn n hdeg)
      refine ⟨k.trans l, fun x hx => ?_, fun x hxK hxt => ?_, by rwa [push_trans], hkB.trans hlB⟩
      · show l (k x) = x
        rw [hkZ x hx, hlZ x hx]
      · rw [push_trans, hlK x hxK hxt, hkeep x hxK hxt]
  suffices ∀ P : Finset (Finset (Fin T.numVertices)), P ⊆ freeTriangles T σ tri →
      ∃ k : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M, (∀ x ∈ Z, k x = x) ∧
        EqOn (push k g) v {x | (carrier T x).card ≤ 2} ∧
        (∀ t ∈ P, HasPoleDegree ((d t).coord (push k g)) 0) ∧ IsBallPush (Z \ {z}) k from
      this _ subset_rfl
  intro P hP
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, by rwa [hrefl], by simp, .refl⟩
  | @insert t P htP ih =>
    obtain ⟨k, hkZ, hkv, hkP, hkB⟩ := ih fun r hr => hP (Finset.mem_insert_of_mem hr)
    have ht := hP (Finset.mem_insert_self t P)
    have hc := continuous_push hι hg k
    have h0 := hne g hg0 k hkZ
    obtain ⟨n, hn⟩ := exists_hasPoleDegree_of_not_south_rim
      ((d t).continuousOn_coord hι (hc.comp_continuousOn (d t).continuousOn))
      (fun ζ hζ => (d t).coord_ne_zero hι hζ
        (h0 _ fun h => disjoint_left.1 hZK h (hsimp t ht (hdim t ht ▸ mem_image_of_mem _ hζ))))
      (fun θ => by rw [hrimK t ht _ hkv _ (norm_rim θ)]; simp [len])
    obtain ⟨l, hlZ, hlK, hl0, hlB⟩ := single t ht _ _ n rfl hc h0 (hkZ z hz ▸ hgz.push k) hkv hn
    refine ⟨k.trans l, fun x hx => ?_, fun x (hx : (carrier T x).card ≤ 2) => ?_, fun r hr => ?_,
      hkB.trans hlB⟩
    · show l (k x) = x
      rw [hkZ x hx, hlZ x hx]
    · rw [push_trans, hlK x (Or.inl hx) fun e => by
        rw [e, (mem_freeTriangles.1 ht).2.1] at hx; omega, hkv hx]
    · rcases Finset.mem_insert.1 hr with rfl | hr
      · rwa [push_trans]
      · have hr' := hP (Finset.mem_insert_of_mem hr)
        refine hcongr r (push k g) _ 0 hr' (fun x hx => ?_) (hkP r hr)
        rw [push_trans, hlK x (hsimp r hr' hx) fun e => ?_]
        have hs := mem_simplex_iff_carrier_subset.1 hx
        rw [e] at hs
        exact htP (Finset.eq_of_subset_of_card_le hs
          (by rw [(mem_freeTriangles.1 hr').2.1, (mem_freeTriangles.1 ht).2.1]) ▸ hr)

end EulerVect
