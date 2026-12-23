/-
States with non-zero value are dominated along chains of simple positive permutations.
-/
import Canon.Export.Surface.Signing
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.StateExponents.Support

/-!
# Chains of simple positive permutations in the state sum

Reordering heights into a stack replaces a state only by states in which negative ends have moved
along their sides towards smaller height.  With the ends of a side numbered against the height,
each such exchange is a chain of simple positive permutations, so the exponents of the trace of a
diagram in normal position come from places which such chains lead to a choice with no bad arc.

## Main results

* `Export.reflTransGen_move_of_lt`: a negative sign moves to any later positive place by a chain.
* `Export.exists_chainSigning_of_repr_ne_zero`: the exponents come from such places.
-/

noncomputable section

open Set Function
open scoped TensorProduct Manifold

namespace Export

open Canon Canon.Skein

/-- A negative sign moves to any later positive place by a chain of simple positive permutations. -/
theorem reflTransGen_move_of_lt {n p q : ℕ} {A : Finset ℕ} (hqn : q < n) (hpq : p < q)
    (hp : p ∈ A) (hq : q ∉ A) :
    Relation.ReflTransGen (IsSimplePositiveMove n) A (insert q (A.erase p)) := by
  obtain ⟨d, hd⟩ : ∃ d, q = p + d + 1 := ⟨q - p - 1, by omega⟩
  induction d generalizing p A with
  | zero =>
    subst hd
    exact .single ⟨p, hqn, hp, hq, rfl⟩
  | succ d ih =>
    by_cases h1 : p + 1 ∈ A
    · refine (ih (A := A) (p := p + 1) (by omega) h1 hq (by omega)).tail
        ⟨p, by omega, ?_, ?_, ?_⟩
      · simp [hp]
      · simp; omega
      · ext r
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases r = p + 1 <;> by_cases r = q <;> simp_all <;> omega
    · have hq' : q ∉ insert (p + 1) (A.erase p) := by simp [hq]; omega
      refine Relation.ReflTransGen.head ⟨p, by omega, hp, h1, rfl⟩ ?_
      have := ih (A := insert (p + 1) (A.erase p)) (p := p + 1) (by omega)
        (Finset.mem_insert_self _ _) hq' (by omega)
      rwa [Finset.erase_insert (fun h => h1 (Finset.mem_of_mem_erase h))] at this

/-- A chain keeps the number of negative places, and raises the sum of their numbers unless it is
empty. -/
theorem card_sum_of_chain {n : ℕ} {A B : Finset ℕ}
    (h : Relation.ReflTransGen (IsSimplePositiveMove n) A B) :
    B.card = A.card ∧ ∑ p ∈ A, p ≤ ∑ p ∈ B, p ∧ (∑ p ∈ A, p = ∑ p ∈ B, p → A = B) := by
  induction h with
  | refl => exact ⟨rfl, le_rfl, fun _ => rfl⟩
  | @tail B' C _ hbc ih =>
    obtain ⟨hc, hs, -⟩ := ih
    obtain ⟨p, -, hp, hp1, rfl⟩ := hbc
    have hq : p + 1 ∉ B'.erase p := fun h => hp1 (Finset.mem_of_mem_erase h)
    have he := Finset.card_erase_add_one hp
    have he' := Finset.add_sum_erase B' (fun q => q) hp
    simp only [Finset.card_insert_of_notMem hq, Finset.sum_insert hq] at *
    exact ⟨by omega, by omega, fun h => absurd h (by omega)⟩

section Triangle

open Canon.IdealTriangulation BasedQuantumTorus MulOpposite

variable {P : MarkedSurface} {R : Type*} [CommRing R]

/-- A state with non-zero value of an embedded diagram in a triangle leads by chains of simple
positive permutations of the numbered negative ends of each side to a state without a bad arc. -/
theorem exists_chain_state_of_value_ne_zero (hP : P.IsIdealTriangle)
    (T : IdealTriangulation P) (ω : Rˣ)
    (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg : T.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)))
    (β : Tangle P.punctured) (hβ : β.IsEmbeddedDiagram) (hloop : β.numLoops = 0)
    (b : Fin β.numArcs → Bool)
    (hb : ∀ i, ∃ f n, T.side f (n + 1) = T.endEdge β (i, b i) ∧
      T.side f n = T.endEdge β (i, !b i))
    (w : β.End → ℕ) (N : Fin T.numEdges → ℕ) (hwN : ∀ p, w p < N (T.endEdge β p))
    (hinj : ∀ p q, T.endEdge β p = T.endEdge β q → w p = w q → p = q)
    (hw : ∀ p q, T.endEdge β p = T.endEdge β q →
      P.BoundaryPrecedes (β.endPoint q).proj.1.1 (β.endPoint p).proj.1.1 → w p < w q)
    (s : β.End → ℤˣ)
    (h : unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ ⟨β, s⟩)) ≠ 0) :
    ∃ s' : β.End → ℤˣ, (∀ i, ¬(s' (i, b i) = -1 ∧ s' (i, !b i) = 1)) ∧ ∀ e,
      Relation.ReflTransGen (IsSimplePositiveMove (N e))
        ((Finset.univ.filter fun p => T.endEdge β p = e ∧ s p = -1).image w)
        ((Finset.univ.filter fun p => T.endEdge β p = e ∧ s' p = -1).image w) := by
  classical
  obtain ⟨-, hside⟩ := hP.numFaces_eq_one_and_side_injective T
  let mk := StatedSkeinAlgebra.mk (R := R) P.puncturedOrientation ω⁻¹
  have hcomp : ∀ p q, β.endComponent p = β.endComponent q → T.endEdge β p = T.endEdge β q :=
    fun p q h => ((T.endEdge_eq_iff).2 (T.mem_edge_of_sameBoundaryEdge
      ((β.sameBoundaryEdge_iff_endComponent_eq p q).2 h) (T.endOnEdge_endEdge β p))).symm
  have hne : ∀ i, T.endEdge β (i, false) ≠ T.endEdge β (i, true) := fun i e => by
    obtain ⟨f, n, h₁, h₂⟩ := hb i
    have hbe : T.endEdge β (i, b i) = T.endEdge β (i, !b i) := by
      cases b i
      exacts [e, e.symm]
    have := hside f (h₁.trans (hbe.trans h₂.symm))
    revert this
    generalize n = m
    revert m
    decide
  obtain ⟨v, hv, hbelow⟩ := hβ.exists_stacked_endHeights fun i h => hne i (hcomp _ _ h)
  -- `Dom t t'`: chains of moves of the numbered negative ends on every side
  let minus : Fin T.numEdges → (β.End → ℤˣ) → Finset β.End := fun e t =>
    Finset.univ.filter fun p => T.endEdge β p = e ∧ t p = -1
  let Dom : (β.End → ℤˣ) → (β.End → ℤˣ) → Prop := fun t t' => ∀ e,
    Relation.ReflTransGen (IsSimplePositiveMove (N e)) ((minus e t).image w) ((minus e t').image w)
  have hrefl : ∀ t, Dom t t := fun t e => .refl
  have htr : ∀ {t t' t''}, Dom t t' → Dom t' t'' → Dom t t'' :=
    fun {t t' t''} h₁ h₂ e => (h₁ e).trans (h₂ e)
  have hmove : ∀ t (m l : β.End), T.endEdge β m = T.endEdge β l → t m = -1 → t l = 1 →
      w m < w l → Dom t (t ∘ Equiv.swap m l) := by
    intro t m l hml hm hl hlt e
    by_cases he : T.endEdge β m = e
    · have hmem : w m ∈ (minus e t).image w :=
        Finset.mem_image_of_mem w (by simp [minus, he, hm])
      have hnmem : w l ∉ (minus e t).image w := fun h => by
        obtain ⟨p, hp, hpl⟩ := Finset.mem_image.1 h
        simp only [minus, Finset.mem_filter] at hp
        obtain rfl := hinj p l (hp.2.1.trans (he.symm.trans hml)) hpl
        rw [hl] at hp
        exact absurd hp.2.2 (by decide)
      have hset : (minus e (t ∘ Equiv.swap m l)).image w =
          insert (w l) (((minus e t).image w).erase (w m)) := by
        have hset' : minus e (t ∘ Equiv.swap m l) = insert l ((minus e t).erase m) := by
          ext p
          rcases eq_or_ne p m with rfl | hpm
          · have : p ≠ l := fun h => by rw [h] at hlt; exact hlt.false
            simp [minus, hl, this]
          rcases eq_or_ne p l with rfl | hpl
          · simp [minus, hm, ← he, hml]
          · simp [minus, hpm, hpl, Equiv.swap_apply_of_ne_of_ne hpm hpl]
        rw [hset', Finset.image_insert]
        congr 1
        ext q
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨p, ⟨hpm, hp⟩, rfl⟩
          refine ⟨fun h => hpm ?_, p, hp, rfl⟩
          simp only [minus, Finset.mem_filter] at hp
          exact hinj p m (hp.2.1.trans he.symm) h
        · rintro ⟨hq, p, hp, rfl⟩
          exact ⟨p, ⟨fun h => hq (h ▸ rfl), hp⟩, rfl⟩
      rw [hset]
      exact reflTransGen_move_of_lt (he ▸ hml ▸ hwN l) hlt hmem hnmem
    · have hsame : ∀ p, T.endEdge β p = e → t p = (t ∘ Equiv.swap m l) p := fun p hp => by
        rw [comp_apply, Equiv.swap_apply_of_ne_of_ne (fun h => he (by rw [← h]; exact hp))
          fun h => he (hml.trans (by rw [← h]; exact hp))]
      have hset : minus e (t ∘ Equiv.swap m l) = minus e t :=
        Finset.filter_congr fun p _ => and_congr_right fun hp => by rw [hsame p hp]
      rw [hset]
  -- the class is a combination of classes of the stack with dominating states
  have hspan : mk ⟨β, s⟩ ∈
      Submodule.span R ((fun t => mk ⟨hβ.withEndHeights v hv, t⟩) '' {t | Dom s t}) := by
    have hown := Tangle.injective_endComponent_height (T := β)
    rw [show mk ⟨β, s⟩ = _ from StatedSkeinAlgebra.mk_congr
      (StatedTangle.isIsotopic_withEndHeights ⟨β, s⟩ hβ hown fun p q _ => Iff.rfl)]
    obtain ⟨_, hrel⟩ := rel_of_forall_exchange β.endComponent
      (r := fun u u' : β.End → Ioo (0 : ℝ) 1 => ∀ hu, ∃ hu', ∀ t,
        mk ⟨hβ.withEndHeights u hu, t⟩ ∈
          Submodule.span R ((fun t' => mk ⟨hβ.withEndHeights u' hu', t'⟩) '' {t' | Dom t t'}))
      (fun h₁ h₂ hu => by
        obtain ⟨hu', h₁⟩ := h₁ hu
        obtain ⟨hu'', h₂⟩ := h₂ hu'
        refine ⟨hu'', fun t => Submodule.span_le.2 ?_ (h₁ t)⟩
        rintro _ ⟨t', ht', rfl⟩
        exact Submodule.span_mono (image_mono fun t'' ht'' => htr ht' ht'') (h₂ t'))
      hown hv
      (fun u _ hsame hu => ⟨hv, fun t => Submodule.subset_span ⟨t, hrefl t,
        (StatedSkeinAlgebra.mk_congr (StatedTangle.isIsotopic_withEndHeights
          ⟨hβ.withEndHeights u hu, t⟩ (hβ.isEmbeddedDiagram_withEndHeights hu) (u := v) hv
          fun p q hc => by
            have hp := congrArg Prod.snd (hβ.proj_endPoint_withEndHeights hu p)
            have hq := congrArg Prod.snd (hβ.proj_endPoint_withEndHeights hu q)
            simp only at hp hq
            exact (show (_ : ℝ) < _ ↔ (u p : ℝ) < (u q : ℝ) by
              rw [← hp, ← hq]; rfl).trans (hsame p q hc))).symm⟩⟩)
      (fun u _ p q hc hlt hgap _ _ hu => by
        have hσ : ∀ e, β.endComponent (Equiv.swap p q e) = β.endComponent e := fun e => by
          rcases eq_or_ne e p with rfl | h1
          · rw [Equiv.swap_apply_left, hc]
          rcases eq_or_ne e q with rfl | h2
          · rw [Equiv.swap_apply_right, hc]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        refine ⟨fun a b h => (Equiv.swap p q).injective (hu (by simpa [hσ] using h)), fun t => ?_⟩
        obtain ⟨a, c, e, hdir⟩ := StatedTangle.exists_mk_withEndHeights_swap_mixed (R := R)
          (A := ω⁻¹) ⟨β, t⟩ hβ hu hc hlt hgap
          fun a b h => (Equiv.swap p q).injective (hu (by simpa [hσ] using h))
        rw [show mk ⟨hβ.withEndHeights u hu, t⟩ = _ from e]
        refine Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, hrefl t, rfl⟩)) ?_
        rcases eq_or_ne c 0 with rfl | hc0
        · rw [zero_smul]
          exact Submodule.zero_mem _
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
        rcases hdir hc0 with ⟨hp, hq, hpr⟩ | ⟨hp, hq, hpr⟩
        · exact hmove t p q (hcomp p q hc) hp hq (hw p q (hcomp p q hc) hpr)
        · rw [show (StatedTangle.state ⟨β, t⟩ ∘ Equiv.swap p q) = t ∘ Equiv.swap q p by
            rw [Equiv.swap_comm]]
          exact hmove t q p (hcomp q p hc.symm) hq hp (hw q p (hcomp q p hc.symm) hpr))
      hown
    exact hrel s
  by_contra hno
  push Not at hno
  refine h (?_ : unop (g (mk ⟨β, s⟩)) = 0)
  refine Submodule.span_induction (p := fun x _ => unop (g x) = 0) ?_ (by simp)
    (fun x y _ _ hx hy => by simp [hx, hy]) (fun c x _ hx => by simp [hx]) hspan
  rintro _ ⟨t, ht, rfl⟩
  have hbad : ∃ i, t (i, b i) = -1 ∧ t (i, !b i) = 1 := by
    by_contra hgood
    push Not at hgood
    obtain ⟨e, he⟩ := hno t hgood
    exact he (ht e)
  obtain ⟨z, hz⟩ := exists_value_eq_zpow_smul_monomial hP T ω g hg
    ⟨hβ.withEndHeights v hv, t⟩ hloop
    (fun i a ha c hc e => (hβ.2.2.2.2 i i a ha c hc e).2)
    (hβ.isEmbeddedDiagram_withEndHeights hv).2.1 (T.endEdge β) (T.endOnEdge_endEdge β) b hb
    (fun i => (i : ℤ)) (fun i j h => Fin.ext (by simpa using h))
    fun i j hij => hbelow i j (by simpa using hij)
  obtain ⟨i, hi⟩ := hbad
  have hzero : (∏ i, if t (i, b i) = -1 ∧ t (i, !b i) = 1 then (0 : R) else 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)
  refine hz.trans ?_
  dsimp only
  rw [hzero, mul_zero, zero_smul]

end Triangle

section Normal

open BasedQuantumTorus MulOpposite TriangleGluing IdealTriangulation Finset SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {R : Type*} [CommRing R] {ω : Rˣ}
  {g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ}
  {α : StatedTangle S.punctured} {β : ∀ k, Skein.Tangle (G.piece k).punctured}
  {c : Fin T.numFaces × Fin 3 → ℕ}

open scoped Classical in
/-- **The exponents of a normal diagram come from dominated signings**: an exponent of the trace
with non-zero coefficient is the crossing numbers less twice the numbers of negative places of a
choice of places glued across the edges and positive on the boundary, which chains of simple
positive permutations on the sides lead to one with no bad arc. -/
theorem exists_chainSigning_of_repr_ne_zero (hn : G.IsNormal Tp α.toTangle β)
    (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun γ =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ γ)))
    (hα : α.IsPlus) (hc : T.IsNormalWithColour α.toTangle c)
    {x : T.gluing.ChekhovFockAlgebra ω}
    (hx : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    {a : Fin T.numEdges → ℤ} (ha : (basis ω T.gluing.skewAdjacency).repr x a ≠ 0) :
    ∃ (M M' : Fin T.numFaces × Fin 3 → ℕ → Prop) (k : Fin T.numEdges → ℕ),
      (T.gluing.IsDominatedSigning c M M' ∧ ∀ l,
        Relation.ReflTransGen (IsSimplePositiveMove (sideCount c l))
          ((range (sideCount c l)).filter (M l)) ((range (sideCount c l)).filter (M' l))) ∧
      (∀ h, k (T.gluing.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card) ∧
      a = fun e => T.gluing.edgeSum (fun l => (c l : ℤ)) e - 2 * k e := by
  obtain ⟨P⟩ := hn.nonempty_sideCoordinates htri hG hc
  have hcd := hc.isCornerData
  have hβd : ∀ j, (β j).IsEmbeddedDiagram :=
    SurfaceGluing.IsPreimage.isEmbeddedDiagram hn.isPreimage hn.isEmbeddedDiagram
  choose b hb using fun k i =>
    exists_side_succ_of_ne (htri k) (Tp k) ((Tp k).endEdge (β k)) (hn.endEdge_ne k i)
  choose v hv using fun (s : ∀ k, (β k).End → ℤˣ) k => exists_value_eq_smul_monomial_endEdge
    (htri k) (Tp k) (g k) (hcorner k) ⟨β k, s k⟩
  obtain ⟨s, hs, hne, hey⟩ := exists_of_repr_ne_zero_of_sum ω π hG.2.1
    (G.compatibleStates α β) _ hx v (fun s k => signSum ((Tp k).endEdge (β k)) (s k))
    (fun s _ k => hv s k) ha
  have hs := (Finset.mem_filter.1 hs).2
  have hval : ∀ k,
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)) ≠ 0 :=
    fun k h => hne k <| by
      have e := congrArg (fun y => (basis ω (Tp k).gluing.skewAdjacency).repr y
        (signSum ((Tp k).endEdge (β k)) (s k))) ((hv s k).symm.trans h)
      simpa [map_smul, basis_repr_monomial] using e
  have hidx : ∀ k p, ∃ (l : Fin T.numFaces × Fin 3) (i : Fin (sideCount c l)),
      P.endAt l i = ⟨k, p⟩ ∧ P.placeIndex ⟨k, p⟩ = i := fun k p => by
    obtain ⟨l, i, hi⟩ := exists_place P.place k p
    exact ⟨l, i, hi.symm, by rw [hi]; exact P.placeIndex_endAt l i⟩
  set size : (k : Fin G.numPieces) → Fin (Tp k).numEdges → ℕ := fun k e =>
    (univ.filter fun p => (Tp k).endEdge (β k) p = e).card
  have hsize : ∀ l, size (P.piece l.1) (P.edge l.1 l.2) = sideCount c l := fun l => by
    simp only [size]
    rw [← Fintype.card_subtype, Fintype.card_congr (P.place l).symm, Fintype.card_fin]
  choose s' hgood hdom using fun k => exists_chain_state_of_value_ne_zero
    (htri k) (Tp k) ω (g k) (hcorner k) (β k) (hβd k) (hn.numLoops_eq k) (b k) (hb k)
    (fun p => P.placeIndex ⟨k, p⟩) (size k)
    (fun p => by
      obtain ⟨l, i, hi, he⟩ := hidx k p
      obtain ⟨rfl, hp⟩ := Sigma.mk.inj hi
      obtain rfl := eq_of_heq hp
      rw [he, (P.place l i).2, hsize]
      exact i.isLt)
    (fun p q he hpq => by
      obtain ⟨l, i, hi, hp'⟩ := hidx k p
      obtain ⟨rfl, hp⟩ := Sigma.mk.inj hi
      obtain rfl := eq_of_heq hp
      obtain ⟨j, rfl⟩ : ∃ j, (P.place l j).1 = q :=
        ⟨(P.place l).symm ⟨q, he.symm.trans (P.place l i).2⟩, by simp⟩
      rw [hp', show P.placeIndex ⟨_, (P.place l j).1⟩ = j from P.placeIndex_endAt l j] at hpq
      rw [Fin.ext hpq])
    (fun p q he h => P.placeIndex_lt htri he h) (s k) (hval k)
  have himage : ∀ (t : ∀ k, (β k).End → ℤˣ) l,
      ((univ.filter fun p => (Tp (P.piece l.1)).endEdge (β (P.piece l.1)) p = P.edge l.1 l.2 ∧
        t (P.piece l.1) p = -1).image fun p => P.placeIndex ⟨P.piece l.1, p⟩) =
      (range (sideCount c l)).filter (P.negativePlaces t l) := fun t l => by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨p, ⟨he, ht⟩, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i, (P.place l i).1 = p := ⟨(P.place l).symm ⟨p, he⟩, by simp⟩
      rw [show P.placeIndex ⟨_, (P.place l i).1⟩ = i from P.placeIndex_endAt l i]
      exact ⟨i.isLt, (P.negativePlaces_iff t l i).2 ht⟩
    · rintro ⟨hq, hneg⟩
      exact ⟨(P.place l ⟨q, hq⟩).1, ⟨(P.place l ⟨q, hq⟩).2,
        (P.negativePlaces_iff t l ⟨q, hq⟩).1 hneg⟩, P.placeIndex_endAt l ⟨q, hq⟩⟩
  set M := P.negativePlaces s with hMdef
  set M' := P.negativePlaces s' with hM'def
  have hchain : ∀ l, Relation.ReflTransGen (IsSimplePositiveMove (sideCount c l))
      ((range (sideCount c l)).filter (M l)) ((range (sideCount c l)).filter (M' l)) := fun l => by
    have h := hdom (P.piece l.1) (P.edge l.1 l.2)
    rw [himage s l, himage s' l, hsize] at h
    exact h
  have hD : T.gluing.IsDominatedSigning c M M' :=
    { glue := P.negativePlaces_glue s hn hs hcd
      boundary := fun l hl p _ => P.not_negativePlaces_of_isBoundarySide s hn hG hα hs l hl p
      out_of_in := fun l j hj ⟨hq, hin⟩ => by
        have hp : j < sideCount c l := by rw [sideCount]; omega
        obtain ⟨e₁, e₂⟩ := place_nextSide_eq P.place b hb P.exists_shift P.opp ⟨j, hp⟩ ⟨_, hq⟩ hj
          (by simp only; have := TriangleGluing.sideCount_nextSide (c := c) l; omega)
        dsimp only at hin
        rw [e₂] at hin
        refine ⟨hp, (Int.units_eq_one_or _).resolve_left fun h1 => hgood _ _ ⟨hin, ?_⟩⟩
        rw [e₁] at h1
        exact h1
      card_eq := fun l => (card_sum_of_chain (hchain l)).1
      sum_le := fun l => (card_sum_of_chain (hchain l)).2.1
      eq_of_sum_eq := fun l h q hq => by
        have e := (card_sum_of_chain (hchain l)).2.2 h
        have := Finset.ext_iff.1 e q
        simpa [hq] using this }
  refine ⟨M, M', fun e => ((range (sideCount c (T.gluing.exists_side_eq e).choose)).filter
    (M (T.gluing.exists_side_eq e).choose)).card, ⟨hD, hchain⟩, fun h => ?_, funext fun e => ?_⟩
  · exact hD.card_negative_eq_of_side_eq hcd (T.gluing.exists_side_eq _).choose_spec.symm
  · set h := (T.gluing.exists_side_eq e).choose
    have he : T.gluing.side h.1 h.2 = e := (T.gluing.exists_side_eq e).choose_spec
    have e₁ := P.exponent_eq s hey h
    have e₂ : T.gluing.edgeSum (fun l => (c l : ℤ)) (T.gluing.side h.1 h.2) = sideCount c h := by
      rw [edgeSum_side hcd h, sideCount]
      exact (Nat.cast_add _ _).symm
    rw [he] at e₁ e₂
    rw [e₁, e₂]

end Normal

end Export

end
