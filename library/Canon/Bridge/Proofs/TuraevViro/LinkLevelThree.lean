/-
The Turaev–Viro invariant of level three of a link exterior.
-/
import Canon.Bridge.Proofs.TuraevViro.Boundary
import Canon.Bridge.Proofs.TuraevViro.ParityPotential
import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Bridge.Proofs.TuraevViro.Transport
import Canon.Bridge.Proofs.TuraevViro.TubesExterior
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.TuraevViro.LevelThreeFactor
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Signs
import Canon.TuraevViro.Invariant

/-!
# Level three of the Turaev–Viro invariant of a link exterior

At level three the admissible colourings are the parities on the edges with even sum round every
face. On the exterior of a link of `n ≥ 1` components these come from parities at the vertices,
ideal ones included, because a sign representation of the link group that is trivial on the
boundary tori kills every meridian. There is one ideal vertex for each boundary torus, so there
are `2 ^ (m + n - 1)` of them with `m` vertices that are not ideal.

## Main results

* `Canon.GluedTriangulation.card_admissibleColorings_three`: the count, on any triangulation on
  which cocycles are coboundaries.
* `Canon.TetrahedralGluing.card_idealVertex`: one ideal vertex for each piece of the truncation
  triangles, when these fall into finitely many connected closed pieces.
* `Knot.Tube.invariant_eq_two_pow_mul_turaevViroSO3`: so at odd levels the invariant is
  `2 ^ (n - 1)` times the `SO(3)` state sum.
-/

noncomputable section

open Set Topology Metric unitInterval
open scoped Manifold ContDiff

namespace Canon.GluedTriangulation

open Classical in
/-- When every system of signs on the edges with product `1` round the faces comes from signs at
the vertices, a connected triangulation has as many admissible colourings at level three as
systems of parities at its vertices that are even at a given one. -/
theorem card_admissibleColorings_three {M : Type*} [TopologicalSpace M]
    (G : Canon.GluedTriangulation M) [PreconnectedSpace G.GluedSpace] (x₀ : G.Vertex)
    (hex : ∀ ε : G.Edge → ℤˣ,
      (∀ f, ε (G.faceEdge f 0) * ε (G.faceEdge f 1) * ε (G.faceEdge f 2) = 1) →
      ∃ g : G.Vertex → ℤˣ, ∀ t a b (h : a ≠ b),
        ε (G.edge t a b h) = g (G.vertex t a) * g (G.vertex t b)) :
    (G.admissibleColorings 3).card = 2 ^ (Nat.card G.Vertex - 1) := by
  -- a parity at the vertices which is even at the given one, for each colouring
  let S := {g : G.Vertex → ℤˣ // g x₀ = 1}
  have hcard : Nat.card S = 2 ^ (Nat.card G.Vertex - 1) := by
    let ψ : S ≃ ({x : G.Vertex // x ≠ x₀} → ℤˣ) :=
      { toFun := fun g x => g.1 x.1
        invFun := fun g => ⟨fun x => if h : x = x₀ then 1 else g ⟨x, h⟩, dif_pos rfl⟩
        left_inv := fun g => Subtype.ext (funext fun x => by
          dsimp only
          split
          · next h => rw [h, g.2]
          · rfl)
        right_inv := fun g => funext fun x => dif_neg x.2 }
    have hne : Nat.card {x : G.Vertex // x ≠ x₀} = Nat.card G.Vertex - 1 := by
      let := Fintype.ofFinite G.Vertex
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    rw [Nat.card_congr ψ, Nat.card_fun, hne, Nat.card_eq_fintype_card (α := ℤˣ),
      Fintype.card_units_int]
  let toSign : ℕ → ℤˣ := fun n => (-1) ^ n
  have hsign : ∀ a b c : ℕ, toSign a * toSign b * toSign c = 1 ↔ Even (a + b + c) :=
    fun a b c => by
    rw [← pow_add, ← pow_add]
    exact neg_one_pow_eq_one_iff_even (by decide)
  let F : S → G.Edge → ℤˣ := fun g =>
    Quot.lift (fun z : G.Tetrahedron × Canon.TetrahedralGluing.LocalEdge =>
      Sym2.lift ⟨fun a b => g.1 (G.vertex z.1 a) * g.1 (G.vertex z.1 b),
        fun a b => mul_comm _ _⟩ z.2.1) (by
      rintro ⟨t, ⟨s, hs⟩⟩ ⟨_, ⟨_, hs'⟩⟩ ⟨i, hi, rfl, rfl⟩
      induction s using Sym2.ind with | _ a b => ?_
      simp only [Sym2.mem_iff, not_or] at hi
      simp only [Sym2.map_mk, Sym2.lift_mk]
      rw [show G.vertex t a = G.vertex (G.partner (t, i)).1 (G.vertexMap (t, i) a) from
          Quot.sound ⟨i, hi.1, rfl⟩,
        show G.vertex t b = G.vertex (G.partner (t, i)).1 (G.vertexMap (t, i) b) from
          Quot.sound ⟨i, hi.2, rfl⟩])
  let col : S → G.Edge → ℕ := fun g x => if F g x = 1 then 0 else 1
  have hcol : ∀ (g : S) t a b (h : a ≠ b),
      toSign (col g (G.edge t a b h)) = g.1 (G.vertex t a) * g.1 (G.vertex t b) := by
    intro g t a b h
    show (-1 : ℤˣ) ^ (if F g (G.edge t a b h) = 1 then 0 else 1) = F g (G.edge t a b h)
    rcases Int.units_eq_one_or (F g (G.edge t a b h)) with h1 | h1 <;> simp [h1]
  rw [← hcard, ← Nat.card_eq_finsetCard, eq_comm]
  have hmem : ∀ g : S, col g ∈ G.admissibleColorings 3 := by
    intro g
    have hle : ∀ x, col g x ≤ 1 := fun x => by dsimp only [col]; split <;> omega
    simp only [Canon.GluedTriangulation.admissibleColorings, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_Iic]
    refine ⟨fun x => hle x, fun x => hle x, fun t => ?_⟩
    have key : ∀ a b c (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
        Canon.IsAdmissibleTriple 3 (col g (G.edge t a b hab)) (col g (G.edge t a c hac))
          (col g (G.edge t b c hbc)) := by
      intro a b c hab hac hbc
      have h := hsign (col g (G.edge t a b hab)) (col g (G.edge t a c hac))
        (col g (G.edge t b c hbc))
      rw [hcol, hcol, hcol] at h
      have c3 : ∀ u v w : ℤˣ, u * v * (u * w) * (v * w) = 1 := by decide
      have := hle (G.edge t a b hab)
      have := hle (G.edge t a c hac)
      have := hle (G.edge t b c hbc)
      have h' := Nat.even_iff.1 (h.1 (c3 _ _ _))
      refine ⟨by omega, by omega, Nat.even_iff.2 h', by omega⟩
    have h012 := key 0 1 2 (by decide) (by decide) (by decide)
    have h123 := key 1 2 3 (by decide) (by decide) (by decide)
    have h013 := key 0 1 3 (by decide) (by decide) (by decide)
    have h023 := key 0 2 3 (by decide) (by decide) (by decide)
    simp only [Canon.IsAdmissibleSextuple, Canon.IsAdmissibleTriple, Nat.even_iff] at *
    omega
  refine Nat.card_eq_of_bijective (fun g => (⟨col g, hmem g⟩ : ↥(G.admissibleColorings 3)))
    ⟨fun g g' h => ?_, fun ⟨c, hc⟩ => ?_⟩
  · have h' : col g = col g' := congrArg Subtype.val h
    have he : ∀ t a b (hab : a ≠ b), g.1 (G.vertex t a) * g.1 (G.vertex t b) =
        g'.1 (G.vertex t a) * g'.1 (G.vertex t b) := fun t a b hab => by
      rw [← hcol g t a b hab, ← hcol g' t a b hab, h']
    rcases G.vertexSign_eq_or_eq_neg he with h1 | h1
    · exact Subtype.ext h1.symm
    · have := congrFun h1 x₀
      rw [Pi.neg_apply, g.2, g'.2] at this
      exact absurd this (by decide)
  · simp only [Canon.GluedTriangulation.admissibleColorings, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_Iic] at hc
    obtain ⟨hle, -, hsix⟩ := hc
    obtain ⟨g, hg⟩ := hex (fun x => toSign (c x)) fun ⟨t, i⟩ => by
      obtain ⟨f00, f01, f02⟩ := G.faceEdge_zero t
      obtain ⟨f10, f11, f12⟩ := G.faceEdge_one t
      obtain ⟨f20, f21, f22⟩ := G.faceEdge_two t
      obtain ⟨f30, f31, f32⟩ := G.faceEdge_three t
      rw [hsign]
      have h := hsix t
      simp only [Canon.IsAdmissibleSextuple, Canon.IsAdmissibleTriple, Nat.even_iff] at h
      rw [Nat.even_iff]
      fin_cases i
      · show (c (G.faceEdge (t, 0) 0) + c (G.faceEdge (t, 0) 1) + c (G.faceEdge (t, 0) 2)) % 2 = 0
        rw [f00, f01, f02]; omega
      · show (c (G.faceEdge (t, 1) 0) + c (G.faceEdge (t, 1) 1) + c (G.faceEdge (t, 1) 2)) % 2 = 0
        rw [f10, f11, f12]; omega
      · show (c (G.faceEdge (t, 2) 0) + c (G.faceEdge (t, 2) 1) + c (G.faceEdge (t, 2) 2)) % 2 = 0
        rw [f20, f21, f22]; omega
      · show (c (G.faceEdge (t, 3) 0) + c (G.faceEdge (t, 3) 1) + c (G.faceEdge (t, 3) 2)) % 2 = 0
        rw [f30, f31, f32]; omega
    refine ⟨⟨fun x => g x * g x₀, Int.units_mul_self _⟩, Subtype.ext (funext ?_)⟩
    refine Quot.ind fun ⟨t, ⟨s, hs⟩⟩ => ?_
    induction s using Sym2.ind with | _ a b => ?_
    have hab : a ≠ b := by simpa using hs
    show col _ (G.edge t a b hab) = c (G.edge t a b hab)
    have h1 := hcol ⟨fun x => g x * g x₀, Int.units_mul_self _⟩ t a b hab
    have h2 : toSign (col ⟨fun x => g x * g x₀, Int.units_mul_self _⟩
        (G.edge t a b hab)) = toSign (c (G.edge t a b hab)) := by
      rw [h1, hg t a b hab]
      have c3 : ∀ u v w : ℤˣ, u * w * (v * w) = u * v := by decide
      exact c3 _ _ _
    have hb1 : ∀ n, n ≤ 1 → n = if toSign n = 1 then 0 else 1 := by
      intro n hn; interval_cases n <;> decide
    rw [hb1 _ (show col _ _ ≤ 1 by dsimp only [col]; split <;> omega), h2, ← hb1 _ (hle _)]

end Canon.GluedTriangulation

namespace Canon.TetrahedralGluing

variable (T : TetrahedralGluing)

/-- If the truncation triangles are the disjoint union of finitely many nonempty preconnected
closed pieces, there are as many ideal vertices as pieces. -/
theorem card_idealVertex {ι : Type} [Finite ι] (B : ι → Set T.GluedSpace)
    (hU : T.truncationTriangles = ⋃ i, B i) (hc : ∀ i, IsClosed (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) (hB : ∀ i, IsPreconnected (B i))
    (hne : ∀ i, (B i).Nonempty) :
    Nat.card {x : T.Vertex // x.IsIdeal} = Nat.card ι := by
  classical
  have hmem : ∀ (p : T.TruncatedPieces) v, T.IsIdealCorner p.1.1 v → T.coordinate p v = 2 / 3 →
      ∃ i, T.proj p ∈ B i := fun p v hv hp => mem_iUnion.1 (hU ▸ ⟨p, rfl, v, hv, hp⟩)
  have huniq : ∀ {x i j}, x ∈ B i → x ∈ B j → i = j := fun hi hj =>
    by_contra fun h => Set.disjoint_left.1 (hd h) hi hj
  -- a preconnected subset of the truncation triangles lies in one piece
  have hpiece : ∀ {A : Set T.GluedSpace}, IsPreconnected A → A ⊆ T.truncationTriangles →
      ∀ {x y}, x ∈ A → y ∈ A → ∀ {i j}, x ∈ B i → y ∈ B j → i = j := by
    intro A hA hsub x y hx hy i j hi hj
    by_contra hij
    have hrest : IsClosed (⋃ k ∈ ({i}ᶜ : Set ι), B k) :=
      (toFinite _).isClosed_biUnion fun k _ => hc k
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hA (B i) _ (hc i) hrest
      (fun z hz => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hU ▸ hsub hz)
        rcases eq_or_ne k i with rfl | hne
        · exact Or.inl hk
        · exact Or.inr (mem_iUnion₂.2 ⟨k, hne, hk⟩))
      ⟨x, hx, hi⟩ ⟨y, hy, mem_iUnion₂.2 ⟨j, Ne.symm hij, hj⟩⟩
    obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 hz2
    exact hk (huniq hk' hz1)
  -- two points of the triangle at one corner lie in one piece
  have htri : ∀ (p q : T.TruncatedPieces) v, p.1.1 = q.1.1 → T.IsIdealCorner p.1.1 v →
      T.coordinate p v = 2 / 3 → T.coordinate q v = 2 / 3 →
      ∀ {i j}, T.proj p ∈ B i → T.proj q ∈ B j → i = j := by
    rintro ⟨⟨t, x⟩, hp⟩ ⟨⟨t', y⟩, hq⟩ v ht hv hpv hqv i j hi hj
    obtain rfl : t = t' := ht
    let z : I → T.TruncatedPieces := fun s =>
      ⟨⟨t, ⟨(1 - (s : ℝ)) • (x : Fin 4 → ℝ) + (s : ℝ) • (y : Fin 4 → ℝ),
        convex_stdSimplex ℝ (Fin 4) x.2 y.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)⟩⟩,
      fun u hu => by
        have h1 := hp u hu
        have h2 := hq u hu
        show (1 - (s : ℝ)) * (x : Fin 4 → ℝ) u + (s : ℝ) * (y : Fin 4 → ℝ) u ≤ 2 / 3
        change (x : Fin 4 → ℝ) u ≤ 2 / 3 at h1
        change (y : Fin 4 → ℝ) u ≤ 2 / 3 at h2
        nlinarith [s.2.1, s.2.2]⟩
    have hz : Continuous z := by
      refine (continuous_sigmaMk.comp ?_).subtype_mk _
      exact Continuous.subtype_mk (by fun_prop) _
    have h0 : z 0 = ⟨⟨t, x⟩, hp⟩ :=
      Subtype.ext (congrArg (Sigma.mk t) (Subtype.ext (by simp; rfl)))
    have h1 : z 1 = ⟨⟨t, y⟩, hq⟩ :=
      Subtype.ext (congrArg (Sigma.mk t) (Subtype.ext (by simp; rfl)))
    refine hpiece (A := range (T.proj ∘ z)) (isPreconnected_range (T.continuous_proj.comp hz)) ?_
      ⟨0, congrArg T.proj h0⟩ ⟨1, congrArg T.proj h1⟩ hi hj
    rintro _ ⟨s, rfl⟩
    refine ⟨z s, rfl, v, hv, ?_⟩
    show (1 - (s : ℝ)) * (x : Fin 4 → ℝ) v + (s : ℝ) * (y : Fin 4 → ℝ) v = 2 / 3
    change (x : Fin 4 → ℝ) v = 2 / 3 at hpv
    change (y : Fin 4 → ℝ) v = 2 / 3 at hqv
    rw [hpv, hqv]; ring
  let centre : ∀ t v, T.IsIdealCorner t v → T.TruncatedPieces := fun t v _ =>
    ⟨⟨t, ⟨fun b => if b = v then 2 / 3 else 1 / 9, ⟨fun b => by dsimp only; split <;> norm_num,
      by fin_cases v <;> simp [Fin.sum_univ_four] <;> norm_num⟩⟩⟩,
      fun b _ => by show (if b = v then (2 / 3 : ℝ) else 1 / 9) ≤ 2 / 3; split <;> norm_num⟩
  have hcentre : ∀ t v h, T.coordinate (centre t v h) v = 2 / 3 := fun t v h => if_pos rfl
  choose κ hκ using fun t v h => hmem (centre t v h) v h (hcentre t v h)
  have hglue : ∀ t v i (hiv : i ≠ v) (h : T.IsIdealCorner t v)
      (h' : T.IsIdealCorner (T.partner (t, i)).1 (T.vertexMap (t, i) v)),
      κ t v h = κ (T.partner (t, i)).1 (T.vertexMap (t, i) v) h' := by
    intro t v i hiv h h'
    -- a point of the common side of the two triangles
    let f : Fin 4 → ℝ := fun b => if b = v then 2 / 3 else if b = i then 0 else 1 / 6
    have hf : f ∈ stdSimplex ℝ (Fin 4) := by
      refine ⟨fun b => by dsimp only [f]; split_ifs <;> norm_num, ?_⟩
      revert hiv
      fin_cases v <;> fin_cases i <;> intro hiv <;>
        simp [f, Fin.sum_univ_four] at hiv ⊢ <;> norm_num
    have hle : ∀ b, f b ≤ 2 / 3 := fun b => by dsimp only [f]; split_ifs <;> norm_num
    let p : T.TruncatedPieces := ⟨⟨t, ⟨f, hf⟩⟩, fun b _ => hle b⟩
    let ρ := T.vertexMap (t, i)
    let q : T.TruncatedPieces := ⟨⟨(T.partner (t, i)).1, ⟨f ∘ ρ.symm, fun b => hf.1 _,
      (Equiv.sum_comp ρ.symm f).trans hf.2⟩⟩, fun b _ => hle _⟩
    have hpq : T.proj p = T.proj q := Quot.sound ⟨i,
      show f i = 0 by simp [f, hiv],
      rfl, fun b => show f (ρ.symm (ρ b)) = f b by rw [ρ.symm_apply_apply]⟩
    obtain ⟨j, hj⟩ := hmem p v h (show f v = 2 / 3 by simp [f])
    have e1 : κ t v h = j := htri (centre t v h) p v rfl h (hcentre t v h)
      (show f v = 2 / 3 by simp [f]) (hκ t v h) hj
    have e2 : j = κ (T.partner (t, i)).1 (T.vertexMap (t, i) v) h' :=
      htri q (centre _ _ h') (ρ v) rfl h' (show f (ρ.symm (ρ v)) = 2 / 3 by simp [f])
        (hcentre _ _ h') (hpq ▸ hj) (hκ _ _ h')
    exact e1.trans e2
  let idx : T.Vertex → Option ι := Quot.lift
    (fun z => if h : T.IsIdealCorner z.1 z.2 then some (κ z.1 z.2 h) else none) (by
    rintro ⟨t, v⟩ _ ⟨i, hi, rfl⟩
    have hiff := T.isIdealCorner_glue (t, i) v (Ne.symm hi)
    by_cases h : T.IsIdealCorner t v
    · rw [dif_pos h, dif_pos (hiff.1 h), hglue t v i hi h (hiff.1 h)]
    · rw [dif_neg h, dif_neg (mt hiff.2 h)])
  have hidx : ∀ x : T.Vertex, x.IsIdeal → ∃ j, idx x = some j := by
    rintro _ ⟨t, v, rfl, h⟩
    exact ⟨_, dif_pos h⟩
  choose g hg using hidx
  refine Nat.card_eq_of_bijective (fun x : {x : T.Vertex // x.IsIdeal} => g x.1 x.2)
    ⟨fun x y hxy => ?_, fun i => ?_⟩
  · obtain ⟨x, t, v, rfl, h⟩ := x
    obtain ⟨y, t', v', rfl, h'⟩ := y
    dsimp only at hxy
    have e1 := (dif_pos h).symm.trans (hg _ ⟨t, v, rfl, h⟩)
    have e2 := (dif_pos h').symm.trans (hg _ ⟨t', v', rfl, h'⟩)
    rw [hxy] at e1
    have e : κ t v h = κ t' v' h' := Option.some.inj (e1.trans e2.symm)
    exact Subtype.ext (T.vertex_eq_of_isPreconnected (hB (κ t v h)) (hU ▸ subset_iUnion B _)
      (p := centre t v h) h (hcentre t v h) (hκ t v h)
      (p' := centre t' v' h') h' (hcentre t' v' h') (e ▸ hκ t' v' h'))
  · obtain ⟨x, hx⟩ := hne i
    obtain ⟨p, v, rfl, hv, hpv⟩ :=
      T.exists_of_mem_truncationTriangles (hU ▸ mem_iUnion.2 ⟨i, hx⟩)
    refine ⟨⟨T.vertex p.1.1 v, p.1.1, v, rfl, hv⟩, Option.some.inj ?_⟩
    rw [← hg, show idx (T.vertex p.1.1 v) = some (κ p.1.1 v hv) from dif_pos hv,
      htri (centre p.1.1 v hv) p v rfl hv (hcentre _ _ hv) hpv (hκ _ _ hv) hx]

end Canon.TetrahedralGluing

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)

/-- The boundary of the exterior is the union of the boundary tori. -/
theorem manifoldBoundary_exterior :
    Canon.IsTopologicalManifoldWithBoundary 3 T.exterior ∧
      Canon.manifoldBoundary 3 T.exterior =
        {x : T.exterior | ∃ i, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
          T.boundaryTorus i} := by
  obtain ⟨cs, hM, -, hbd⟩ := T.exists_orientedLinkAtlas
  refine ⟨Canon.isTopologicalManifoldWithBoundary_of_chartedSpace, ?_⟩
  rw [Canon.manifoldBoundary_eq_boundary]
  refine Set.ext fun x => (hbd x).trans (exists_congr fun i => ⟨?_, ?_⟩)
  · rintro ⟨⟨z, w⟩, hw, hx⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [T.circleTube_exp] at hx
    exact ⟨(t, w), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 hw⟩, hx⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩
    exact ⟨(Circle.exp t, w), mem_sphere_zero_iff_norm.1 hw, (T.circleTube_exp i t w).trans hx⟩

/-- The boundary torus of a component is preconnected. -/
theorem isPreconnected_boundaryTorus (i : Fin n) : IsPreconnected (T.boundaryTorus i) :=
  (isPreconnected_univ.prod (isPreconnected_sphere
    (Complex.rank_real_complex ▸ Cardinal.one_lt_two) 0 1)).image _ (T.continuous i).continuousOn

/-- A homomorphism of the fundamental group of a space homeomorphic to the exterior is trivial if
it is trivial on the loops at the boundary tori, joined to the base point by any path. -/
theorem eq_one_of_forall_boundary {X : Type*} [TopologicalSpace X] (e : X ≃ₜ T.exterior) (x₀ : X)
    {A : Type*} [Group A] (Φ : FundamentalGroup X x₀ →* A)
    (hΦ : ∀ (y : X) (α : Path x₀ y) (γ : Path y y),
      (∀ t, ∃ i, (e (γ t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus i) →
        Φ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (α.trans (γ.trans α.symm)))) = 1) : Φ = 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let c : L.complementOf Finset.univ ≃ₜ L.complement :=
    Homeomorph.setCongr (congrArg SetLike.coe L.complementOf_univ)
  let j : C(L.complementOf Finset.univ, X) :=
    (e.symm : C(T.exterior, X)).comp (T.exteriorRetraction.comp (c : C(_, _)))
  let i : C(X, L.complementOf Finset.univ) :=
    (c.symm : C(_, _)).comp (T.exteriorInclusion.comp (e : C(X, T.exterior)))
  have hji : ∀ x, j (i x) = x := fun x => by
    show e.symm (T.exteriorRetraction (c (c.symm (T.exteriorInclusion (e x))))) = x
    rw [c.apply_symm_apply, T.exteriorRetraction_exteriorInclusion, e.symm_apply_apply]
  obtain ⟨b, rfl⟩ : ∃ b, j b = x₀ := ⟨i x₀, hji x₀⟩
  have hkill : ∀ k, FundamentalGroup.KillsLoop Φ (j.comp (T.meridianOf Finset.univ k)) := by
    intro k g hg
    obtain ⟨q, hq⟩ := hg
    have h := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply q g
    rw [hq, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.symm_symm] at h
    rw [← h]
    refine hΦ _ q (FundamentalGroup.circleLoop _) fun t => ⟨k, ?_⟩
    set z := Circle.exp (2 * Real.pi * (t : ℝ))
    refine ⟨(0, (z : ℂ)), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩, ?_⟩
    show _ = ((e (e.symm (T.exteriorRetraction (c (T.meridianOf Finset.univ k z))))) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    rw [e.apply_symm_apply]
    show _ = T.shrink 1 (T k (0, (z : ℂ)))
    rw [T.shrink_of_mem_exterior le_rfl (T.apply_mem_exterior_iff.2 (Circle.norm_coe z).ge)]
  have hzero := T.eq_one_of_forall_meridianOf Finset.univ (Φ.comp (FundamentalGroup.map j b))
    fun k _ => (hkill k).comp_map j
  -- the induced map is surjective, the composite with `i` being the identity
  refine MonoidHom.ext fun g => ?_
  induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
  let β : Path b (i (j b)) :=
    ((T.isPathConnected_complementOf Finset.univ).joinedIn _ b.2 _ (i (j b)).2).joined_subtype
      |>.somePath
  have h := hzero (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (β.trans ((γ.map i.continuous).trans β.symm))))
  rw [MonoidHom.one_apply]
  rw [MonoidHom.comp_apply] at h
  let δ : Path (j b) (j b) := (β.map j.continuous).cast rfl (hji (j b)).symm
  have e1 : FundamentalGroup.map j b (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (β.trans ((γ.map i.continuous).trans β.symm)))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ.trans (γ.trans δ.symm))) := by
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
    show j ((β.trans ((γ.map i.continuous).trans β.symm)) s) = (δ.trans (γ.trans δ.symm)) s
    simp only [Path.trans_apply]
    split_ifs <;> simp [δ, hji]
  have e2 : ∀ (p q : Path (j b) (j b)), Φ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (p.trans q))) =
      Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) *
        Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) := fun p q => by
    rw [← map_mul]; rfl
  rw [e1, e2, e2, FundamentalGroup.fromPath] at h
  have e3 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ.symm) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))⁻¹ := rfl
  rw [show Path.Homotopic.Quotient.mk δ.symm = _ from e3, map_inv] at h
  set a := Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
  set c := Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  calc c = a * (a⁻¹ * c * a) * a⁻¹ := by group
    _ = 1 := by rw [h]; group

open Classical in
/-- At level three a triangulation of the exterior of a link of `n ≥ 1` components has as many
admissible colourings as there are parities at its vertices up to a global one: one ideal vertex
stands at each boundary torus. -/
theorem card_admissibleColorings_three_link (hn : 0 < n) (G : Canon.GluedTriangulation T.exterior) :
    (G.admissibleColorings 3).card = 2 ^ (G.numInteriorVertices + (n - 1)) := by
  obtain ⟨-, hbd⟩ := T.manifoldBoundary_exterior
  let R := G.toTetrahedralGluing
  obtain ⟨e, -, hb⟩ : {e : R.GluedSpace ≃ₜ T.exterior //
      Canon.IsTopologicalManifoldWithBoundary 3 T.exterior ∧
      e '' R.truncationTriangles = Canon.manifoldBoundary 3 T.exterior} := G.boundaryHomeomorph
  obtain ⟨sgn, hsgn⟩ := R.exists_isSigned_of_injective Canon.isOrientableManifold_sphere
    (g := fun x => (e x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (by fun_prop)
    (Subtype.val_injective.comp e.injective)
  have : PathConnectedSpace T.exterior := T.pathConnectedSpace_linkExterior
  have : PathConnectedSpace R.GluedSpace :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  -- the pieces of the truncation triangles are the boundary tori
  let B : Fin n → Set R.GluedSpace := fun i =>
    {x | (e x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus i}
  have hU : R.truncationTriangles = ⋃ i, B i := by
    rw [← e.preimage_image R.truncationTriangles, hb, hbd]
    ext x
    simp [B]
  have hpoint : ∀ i, T i (0, 1) ∈ T.exterior := fun i => T.apply_mem_exterior_iff.2 (by simp)
  have hne : ∀ i, (B i).Nonempty := fun i => ⟨e.symm ⟨_, hpoint i⟩, by
    show ((e (e.symm ⟨_, hpoint i⟩) : T.exterior) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      T.boundaryTorus i
    rw [e.apply_symm_apply]
    exact ⟨(0, 1), ⟨mem_univ _, by simp⟩, rfl⟩⟩
  have hsub : ∀ i, T.boundaryTorus i ⊆ T.exterior := by
    rintro i _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact T.apply_mem_exterior_iff.2 (mem_sphere_zero_iff_norm.1 hw).ge
  have hpre : ∀ i, IsPreconnected (B i) := fun i => by
    have h : IsPreconnected (Subtype.val ⁻¹' T.boundaryTorus i : Set T.exterior) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (hsub i)]
        exact T.isPreconnected_boundaryTorus i)
    exact (e.isPreconnected_preimage).2 h
  have hclosed : ∀ i, IsClosed (B i) := fun i => by
    have hK : IsCompact (T.boundaryTorus i) := by
      obtain ⟨h⟩ := T.nonempty_homeomorph_boundaryTorus i
      exact isCompact_iff_compactSpace.2 h.symm.compactSpace
    exact hK.isClosed.preimage (by fun_prop)
  have hd : Pairwise fun i j => Disjoint (B i) (B j) := fun i j hij =>
    Set.disjoint_left.2 fun x hi hj => by
      obtain ⟨⟨s, w⟩, -, h1⟩ := hi
      obtain ⟨⟨s', w'⟩, -, h2⟩ := hj
      exact hij (T.injective (h1.trans h2.symm)).1
  have hideal := R.card_idealVertex B hU hclosed hd hpre hne
  obtain ⟨x, hx⟩ := hne ⟨0, hn⟩
  obtain ⟨p, v, -, hv, -⟩ :=
    R.exists_of_mem_truncationTriangles (hU.symm ▸ mem_iUnion.2 ⟨_, hx⟩)
  -- every system of parities comes from one at the vertices
  have hex : ∀ ε : R.Edge → ℤˣ,
      (∀ f, ε (R.faceEdge f 0) * ε (R.faceEdge f 1) * ε (R.faceEdge f 2) = 1) →
      ∃ g : R.Vertex → ℤˣ, ∀ t a b (h : a ≠ b),
        ε (R.edge t a b h) = g (R.vertex t a) * g (R.vertex t b) :=
    R.exists_vertexSign hsgn (x₀ := R.proj p) fun Φ hΦ =>
      T.eq_one_of_forall_boundary e (R.proj p) Φ fun y α γ hγ => hΦ y α γ fun t => by
        rw [hU, mem_iUnion]
        exact hγ t
  have : PreconnectedSpace G.GluedSpace := inferInstanceAs (PreconnectedSpace R.GluedSpace)
  rw [G.card_admissibleColorings_three (R.vertex p.1.1 v) hex]
  congr 1
  have hsum : Nat.card R.Vertex = G.numInteriorVertices + n := by
    rw [← Nat.card_congr (Equiv.sumCompl fun x : R.Vertex => x.IsIdeal), Nat.card_sum, hideal,
      Nat.card_eq_fintype_card, Fintype.card_fin, add_comm]
    rfl
  rw [show Nat.card G.Vertex = Nat.card R.Vertex from rfl, hsum]
  omega

/-- At odd levels the Turaev–Viro invariant of a space homeomorphic to the exterior of a tube of
a link of `n ≥ 1` components of the 3-sphere is `2 ^ (n - 1)` times the `SO(3)` state sum, on
every triangulation. -/
theorem invariant_eq_two_pow_mul_turaevViroSO3 (hn : 0 < n) {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ T.exterior) (G : TuraevViro.GluedTetrahedra M) {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * r)) :
    G.invariant r A = 2 ^ (n - 1) * G.turaevViroSO3 r A := by
  classical
  obtain ⟨hX, -⟩ := T.manifoldBoundary_exterior
  set G' := G.mapHomeo e
  rw [show G.invariant r A = G'.turaevViro r A from rfl,
    show G.turaevViroSO3 r A = G'.turaevViroSO3 r A from rfl,
    G'.turaevViro_eq_card_mul_turaevViroSO3 hr hr3 hA]
  have hc : (G'.admissibleColourings 3).card =
      ((G'.toOtherTriangulation hX).admissibleColorings 3).card := by
    refine Finset.card_bij' (fun c _ => c ∘ G'.otherEdgeEquiv.symm)
      (fun c _ => c ∘ G'.otherEdgeEquiv) ?_ ?_ (fun c _ => by funext x; simp)
      (fun c _ => by funext x; simp)
    · intro c hc
      refine (G'.mem_admissibleColourings_iff_other hX (by decide) _).1 ?_
      simpa [Function.comp_assoc] using hc
    · intro c hc
      exact (G'.mem_admissibleColourings_iff_other hX (by decide) c).2 hc
  rw [hc, T.card_admissibleColorings_three_link hn, Canon.GluedTriangulation.numInteriorVertices,
    ← Nat.card_congr G'.otherVertexEquiv, Nat.cast_pow, Nat.cast_ofNat, pow_add,
    mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]

end Knot.Tube
