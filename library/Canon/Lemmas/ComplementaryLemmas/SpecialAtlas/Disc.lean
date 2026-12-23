/-
The framed local systems of the disc with three marked points in all its triangulations.
-/
import Canon.Lemmas.FockGoncharov.ConstantCorners
import Canon.Lemmas.FockGoncharov.FlagSymmetry
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Reconstruction
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Thrice.Shape
import Canon.Lemmas.Surface.IdealRealization.EulerCharacteristic

/-!
# The triple ratio on the disc with three marked points

Every ideal triangulation of the closed disc with three marked points on its boundary has a single
triangle, with its corners at the three points.  For `m = 3` its only coordinate is the triple
ratio of the three flags, or the inverse of it.

## Main definitions and statements

* `ComplementaryLemmas.SpecialAtlas.tripleRatio L`: the triple ratio of a framed local system of the disc.
* `ComplementaryLemmas.SpecialAtlas.exists_tripleRatio_eq`: it is the coordinate in every triangulation, or
  its inverse.
-/

open FockGoncharov HigherTeichmuller Surface GarsideBaxter.DonaldsonThomas TriangleDisc
open Filter Topology

noncomputable section

namespace ComplementaryLemmas.SpecialAtlas

universe u v

variable {K : Type v} [Field K] {m : ℕ}

section Ratio

/-- A minor of three frames of a space of dimension three, from the rows that it picks. -/
theorem wedgeMinor_three (x : Fin 3 → Fin 3 → Fin 3 → K) (a : Fin 3 → ℕ) (h : ∑ i, a i = 3)
    (u : Fin 3 → Fin 3 → K)
    (hu : ∀ j c, (fun j : Fin 3 =>
      let p := finSigmaFinEquiv.symm (Fin.cast h.symm j)
      x p.1 (Fin.castLE
        ((Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ p.1)).trans h.le)
        p.2)) j c = u j c) :
    wedgeMinor x a = (Matrix.of u).det := by
  rw [wedgeMinor, dif_pos h]
  exact congrArg Matrix.det (Matrix.ext hu)

/-- Exchanging two flags inverts the triple ratio. -/
theorem vertexCoordinate_neg_index (F : Fin 3 → Flag K 3) :
    vertexCoordinate (fun i => F (-i)) ![1, 1, 1] = (vertexCoordinate F ![1, 1, 1])⁻¹ := by
  have r0 : (![1, 1, 1] : Fin 3 → ℕ) - Pi.single 0 1 + Pi.single 1 1 = ![0, 2, 1] := by decide
  have r1 : (![1, 1, 1] : Fin 3 → ℕ) - Pi.single 1 1 + Pi.single 2 1 = ![1, 0, 2] := by decide
  have r2 : (![1, 1, 1] : Fin 3 → ℕ) - Pi.single 2 1 + Pi.single 0 1 = ![2, 1, 0] := by decide
  have r3 : (![1, 1, 1] : Fin 3 → ℕ) + Pi.single 0 1 - Pi.single 1 1 = ![2, 0, 1] := by decide
  have r4 : (![1, 1, 1] : Fin 3 → ℕ) + Pi.single 1 1 - Pi.single 2 1 = ![1, 2, 0] := by decide
  have r5 : (![1, 1, 1] : Fin 3 → ℕ) + Pi.single 2 1 - Pi.single 0 1 = ![0, 1, 2] := by decide
  have key : ∀ x : Fin 3 → Fin 3 → Fin 3 → K, vertexXRatio x ![1, 1, 1] =
      (Matrix.of ![x 1 0, x 1 1, x 2 0]).det * (Matrix.of ![x 0 0, x 2 0, x 2 1]).det *
          (Matrix.of ![x 0 0, x 0 1, x 1 0]).det /
        ((Matrix.of ![x 0 0, x 0 1, x 2 0]).det * (Matrix.of ![x 0 0, x 1 0, x 1 1]).det *
          (Matrix.of ![x 1 0, x 2 0, x 2 1]).det) := fun x => by
    simp only [vertexXRatio, r0, r1, r2, r3, r4, r5]
    rw [wedgeMinor_three x ![0, 2, 1] (by decide) ![x 1 0, x 1 1, x 2 0]
        (fun j c => by fin_cases j <;> rfl),
      wedgeMinor_three x ![1, 0, 2] (by decide) ![x 0 0, x 2 0, x 2 1]
        (fun j c => by fin_cases j <;> rfl),
      wedgeMinor_three x ![2, 1, 0] (by decide) ![x 0 0, x 0 1, x 1 0]
        (fun j c => by fin_cases j <;> rfl),
      wedgeMinor_three x ![2, 0, 1] (by decide) ![x 0 0, x 0 1, x 2 0]
        (fun j c => by fin_cases j <;> rfl),
      wedgeMinor_three x ![1, 2, 0] (by decide) ![x 0 0, x 1 0, x 1 1]
        (fun j c => by fin_cases j <;> rfl),
      wedgeMinor_three x ![0, 1, 2] (by decide) ![x 1 0, x 2 0, x 2 1]
        (fun j c => by fin_cases j <;> rfl)]
  simp only [vertexCoordinate, key, inv_div]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, neg_zero, (by decide : -(1 : Fin 3) = 2),
    (by decide : -(2 : Fin 3) = 1)]
  ring

end Ratio

section Constant

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M}
  {F E : Type*}

/-- The flag of a system with trivial transport at a corner is the one at the marked point. -/
theorem isCornerFlag_constantSystem_iff (T : IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (Φ : P → Flag K m) (f : F) (i : Fin 3) (y : idealTriangle) (G : Flag K m) :
    IsCornerFlag T (constantSystem Φ) f i y G ↔ G = Φ (cornerPoint T (f, i)) := by
  have := neBot_corner i
  constructor
  · rintro ⟨p, hp, hG⟩
    obtain ⟨z, hz⟩ := hG.exists
    rw [hz, ← eq_cornerPoint hp]
    exact one_smul _ _
  · rintro rfl
    exact ⟨cornerPoint T (f, i), tendsto_cornerPoint T f i,
      Eventually.of_forall fun z => (one_smul _ _).symm⟩

end Constant

section Disc

variable {F E : Type*}

/-- The marked points of the disc are in the closure of the others. -/
theorem dense_compl_marks : Dense ((marks : Set Space)ᶜ) := by
  have : ConnectedSpace Space := isConnected_iff_connectedSpace.1
    ((convex_closedBall _ _).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  have : Nontrivial Space := ⟨mark 0, mark 1, fun h => absurd (mark_injective h) (by decide)⟩
  have : ∀ x : Space, (𝓝[≠] x).NeBot :=
    ConnectedSpace.neBot_nhdsWithin_compl_of_nontrivial_of_t1space
  simpa [Set.compl_eq_univ_sdiff] using dense_univ.sdiff_finset marks

/-- A triangulation of the disc with three marked points is one triangle, without glued sides and
with its corners at the three points. -/
theorem exists_face (T : IdealTriangulation ↥((marks : Set Space)ᶜ) F E) :
    ∃ f : F, (∀ g, g = f) ∧ Function.Injective (T.side f) ∧
      Function.Injective fun i => markIndex (cornerPoint T (f, i)) := by
  have hF : Nat.card F = 1 := by
    rw [T.card_faces_eq_card_faces triangulation, Nat.card_unique]
  have hE : Nat.card E = 3 := by
    rw [T.card_edges_eq_card_edges triangulation, Nat.card_fin]
  obtain ⟨hsub, ⟨f⟩⟩ := Nat.card_eq_one_iff_unique.1 hF
  have huniq : ∀ g, g = f := fun g => Subsingleton.elim _ _
  refine ⟨f, huniq, ?_, ?_⟩
  · refine (Function.Surjective.bijective_of_nat_card_le (fun e => ?_) (by simp [hE])).1
    obtain ⟨g, k, h⟩ := T.side_surjective e
    exact ⟨k, huniq g ▸ h⟩
  · refine Finite.injective_iff_surjective.2 fun j => ?_
    obtain ⟨⟨g, k⟩, h⟩ := Thrice.cornerPoint_surjective T dense_compl_marks ⟨mark j, mark_mem j⟩
    refine ⟨k, ?_⟩
    rw [← huniq g]
    exact (congrArg markIndex h).trans (markIndex_mark j)

/-- For `m = 3` the inner vertices of a triangulation of the disc are the middle of its face. -/
theorem eq_middle {T : IdealTriangulation ↥((marks : Set Space)ᶜ) F E} {f : F}
    (hf : ∀ g, g = f) (hT : Function.Injective (T.side f)) (v : Cluster.InnerVertex T.side 3)
    {p : Cluster.TriangleVertex 3} (hp : v.1 = Quot.mk _ (f, p)) :
    Cluster.faceWeight p = ![1, 1, 1] := by
  have h : ∀ k : Fin 3, Cluster.faceWeight p (k + 2) ≠ 0 := fun k hk => by
    obtain ⟨⟨g, l⟩, hne, hs⟩ := v.2 (f, p) hp.symm k hk
    obtain rfl := hf g
    exact hne (congrArg (Prod.mk g) (hT hs))
  have h0 := h 1
  have h1 := h 2
  have h2 := h 0
  have hs := p.sum_eq
  simp only [Cluster.faceWeight, (by decide : (1 + 2 : Fin 3) = 0),
    (by decide : (2 + 2 : Fin 3) = 1), (by decide : (0 + 2 : Fin 3) = 2), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 ⊢
  have hx : p.x = 1 := by omega
  have hy : p.y = 1 := by omega
  have hz : p.z = 1 := by omega
  rw [hx, hy, hz]

/-- For `m = 3` a triangulation of the disc has one inner vertex. -/
theorem exists_middle (T : IdealTriangulation ↥((marks : Set Space)ᶜ) F E) :
    ∃ v : Cluster.InnerVertex T.side 3, ∀ w, w = v := by
  obtain ⟨f, hf, hT, -⟩ := exists_face T
  have hglue : ∀ a b, ¬ Cluster.VertexGlued T.side 3 a b := by
    rintro ⟨a, p⟩ ⟨b, q⟩ ⟨k, l, hne, hs, -⟩
    obtain rfl := hf a
    obtain rfl := hf b
    exact hne (congrArg (Prod.mk b) (hT hs))
  have hinj : ∀ a b, Quot.mk (Cluster.VertexGlued T.side 3) a = Quot.mk _ b → a = b :=
    fun a b h => congrArg (Quot.lift id fun a b e => absurd e (hglue a b)) h
  let p₀ : Cluster.TriangleVertex 3 := .of 1 1 1 (by decide)
  refine ⟨⟨Quot.mk _ (f, p₀), fun a ha k hk => ?_⟩, fun w => Subtype.ext ?_⟩
  · obtain rfl := hinj _ _ ha
    fin_cases k <;> simp [Cluster.faceWeight, p₀] at hk
  · obtain ⟨⟨g, p⟩, hp⟩ := Quot.exists_rep w.1
    obtain rfl := hf g
    have h := eq_middle hf hT w hp.symm
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    obtain ⟨x, y, z, hv⟩ := p
    simp only [Cluster.faceWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    subst h0 h1 h2
    exact hp.symm

/-- The coordinate of a system with trivial transport is the triple ratio of its flags in some
triangulations of the disc, and the inverse of it in the others. -/
theorem exists_exponent (T : IdealTriangulation ↥((marks : Set Space)ᶜ) F E) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ∀ (K : Type v) [Field K] (Φ : Fin 3 → Flag K 3) (x : Cluster.InnerVertex T.side 3 → K),
        HasInnerCoordinates T (discSystem Φ) x → ∀ v, x v = vertexCoordinate Φ ![1, 1, 1] ^ e := by
  obtain ⟨f, hf, hT, hl⟩ := exists_face T
  set l : Fin 3 → Fin 3 := fun i => markIndex (cornerPoint T (f, i)) with hldef
  have key : ∀ (K : Type v) [Field K] (Φ : Fin 3 → Flag K 3)
      (x : Cluster.InnerVertex T.side 3 → K), HasInnerCoordinates T (discSystem Φ) x →
        ∀ v, x v = vertexCoordinate (fun i => Φ (l i)) ![1, 1, 1] := fun K _ Φ x hx v => by
    obtain ⟨G, hG, -, hv⟩ := hx.1 f
    obtain rfl : G = fun i => Φ (l i) :=
      funext fun i => (isCornerFlag_constantSystem_iff T _ f i _ _).1 (hG i)
    obtain ⟨⟨g, p⟩, hp⟩ := Quot.exists_rep v.1
    obtain rfl := hf g
    have hw := eq_middle hf hT v hp.symm
    rw [← hw]
    exact hv v p hp.symm (by rw [hw]; decide)
  have hrot : ∀ (K : Type v) [Field K] (c : Fin 3) (Φ : Fin 3 → Flag K 3),
      vertexCoordinate (fun i => Φ (c + i)) ![1, 1, 1] = vertexCoordinate Φ ![1, 1, 1] :=
    fun K _ c Φ => by
      have h1 : ∀ Ψ : Fin 3 → Flag K 3, vertexCoordinate (fun i => Ψ (i + 1)) ![1, 1, 1] =
          vertexCoordinate Ψ ![1, 1, 1] := fun Ψ => by
        simpa [(by decide : (fun p : Fin 3 => (![1, 1, 1] : Fin 3 → ℕ) (p + 1)) = ![1, 1, 1])]
          using vertexCoordinate_cyclic Ψ ![1, 1, 1]
      fin_cases c
      · simp
      · simpa [add_comm] using h1 Φ
      · simpa [add_comm, add_assoc, add_left_comm, (by decide : (1 + 1 : Fin 3) = 2)] using
          (h1 fun i => Φ (i + 1)).trans (h1 Φ)
  rcases Thrice.reflection_or_rotation l hl with h | h
  · refine ⟨-1, Or.inr rfl, fun K _ Φ x hx v => ?_⟩
    rw [key K Φ x hx v, zpow_neg_one, ← vertexCoordinate_neg_index, ← hrot K (-l 0) fun i => Φ (-i)]
    exact congrArg (vertexCoordinate · ![1, 1, 1]) (funext fun i => congrArg Φ (by
      rw [h i]; abel))
  · refine ⟨1, Or.inl rfl, fun K _ Φ x hx v => ?_⟩
    rw [key K Φ x hx v, zpow_one, ← hrot K (l 0) Φ]
    exact congrArg (vertexCoordinate · ![1, 1, 1]) (funext fun i => congrArg Φ (h i))

/-- A framed local system with coordinates on the disc has trivial transport. -/
theorem exists_isIsomorphic_discSystem {T : IdealTriangulation ↥((marks : Set Space)ᶜ) F E}
    {L : FramedLocalSystem K 3 marks} {x : Cluster.InnerVertex T.side 3 → K}
    (hx : HasInnerCoordinates T L x) : ∃ Φ : Fin 3 → Flag K 3, L.IsIsomorphic (discSystem Φ) := by
  obtain ⟨f, hf, hT, hl⟩ := exists_face T
  set l : Fin 3 → Fin 3 := fun i => markIndex (cornerPoint T (f, i)) with hldef
  obtain ⟨v, hv⟩ := exists_middle T
  obtain ⟨G, hG, hr⟩ := exists_vertexCoordinate_eq (fun _ : TripleIndex 3 => x v)
    fun _ => HasInnerCoordinates.ne_zero hx v
  let π := Equiv.ofBijective l (Finite.injective_iff_bijective.1 hl)
  refine ⟨G ∘ π.symm, isIsomorphic_of_hasInnerCoordinates (T := T) (x := x) (by decide) hx
    ⟨fun g => ?_, fun g g' k k' hs hne => ?_⟩⟩
  · obtain rfl := hf g
    refine ⟨G, fun i => (isCornerFlag_constantSystem_iff T _ g i _ _).2 ?_, hG,
      fun w p hp _ => ?_⟩
    · exact congrArg G (π.symm_apply_apply i).symm
    · rw [hv w, eq_middle hf hT w hp]
      exact (hr ⟨![1, 1, 1], by decide⟩).symm
  · obtain rfl := hf g
    obtain rfl := hf g'
    exact absurd (congrArg (Prod.mk g') (hT hs)) hne

open Classical in
/-- The triple ratio of a framed local system of the disc with three marked points, that of the
flags at these points in a trivialisation; it is `0` if there is none. -/
def tripleRatio (L : FramedLocalSystem K 3 marks) : K :=
  if h : ∃ Φ : Fin 3 → Flag K 3, L.IsIsomorphic (discSystem Φ) then
    vertexCoordinate h.choose ![1, 1, 1] else 0

/-- In every triangulation of the disc the coordinate is the triple ratio, or its inverse. -/
theorem exists_tripleRatio_eq (T : IdealTriangulation ↥((marks : Set Space)ᶜ) F E) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ (K : Type v) [Field K] (L : FramedLocalSystem K 3 marks)
      (x : Cluster.InnerVertex T.side 3 → K), HasInnerCoordinates T L x →
        ∀ v, tripleRatio L = x v ^ e := by
  obtain ⟨e, he, h⟩ := exists_exponent.{v} T
  refine ⟨e, he, fun K _ L x hx v => ?_⟩
  have hL := exists_isIsomorphic_discSystem hx
  rw [tripleRatio, dif_pos hL,
    h K _ x (hasInnerCoordinates_of_isIsomorphic (by decide) hx hL.choose_spec) v, ← zpow_mul]
  rcases he with rfl | rfl <;> simp

end Disc

end ComplementaryLemmas.SpecialAtlas
