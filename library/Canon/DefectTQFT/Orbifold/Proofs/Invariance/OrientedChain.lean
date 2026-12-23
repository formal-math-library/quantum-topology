import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.CollarSigns
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.RelativeChain
import Canon.DefectTQFT.Proofs.PL.Filling
import Canon.DefectTQFT.Proofs.PL.Transport
import Canon.Lemmas.DefectTQFT.Orbifold.Capped
import Canon.Lemmas.DefectTQFT.Pachner.Away.RelativeCycle
import Canon.Lemmas.Manifold.ElimCollar

/-!
# Oriented triangulations with one full boundary are joined by oriented moves

Two triangulations of class `C¹` of an oriented manifold whose boundaries carry one triangulation
as full subcomplexes have their completions by a cone on the boundary joined by bistellar moves
away from the apex that carry the cycle of fundamental signs of the one to that of the other: each
folds onto its collared form, and the collared forms share one chain on a common subdivision,
whose degree is one on both sides.

Everything here serves the proof that an orbifold does not depend on the triangulation.

## Main results

* `DefectTQFT.signedMoves_of_fullBoundary`: the chain of moves with their cycles.
* `DefectTQFT.BordismTriangulation.IsFull.signedMoves`: the case of bordisms.
-/

open scoped ContDiff
open Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT.Away
open Canon.Stellar (baseFaces push push_push push_congr IsCycle)

noncomputable section

namespace DefectTQFT

section Chains

variable {V : Type*} {n : ℕ}

/-- Pushing a chain of the completion and reading it off the apex commute. -/
theorem Away.baseChain_push_map (f : V → V) (c : (Fin (n + 1) → Option V) →₀ ℤ) :
    baseChain (push (Option.map f) c) = push f (baseChain c) := by
  classical
  refine Finsupp.ext fun t => ?_
  rw [← baseChain_push_some (push f (baseChain c)), baseChain_apply, baseChain_apply, push_push,
    show some ∘ f = Option.map f ∘ some from rfl, ← push_push, ← sub_eq_zero,
    ← Finsupp.sub_apply, ← Canon.Stellar.push_sub]
  by_contra hne
  obtain ⟨h, hh, he⟩ :=
    Canon.Stellar.exists_of_mem_support_push (Finsupp.mem_support_iff.2 hne)
  have hsome : ∀ i, ∃ x, h i = some x := fun i => by
    have := congrFun he i
    cases hi : h i with
    | none => simp [hi] at this
    | some x => exact ⟨x, rfl⟩
  choose s hs using hsome
  obtain rfl : h = some ∘ s := funext hs
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero, push,
    Finsupp.mapDomain_apply (Option.some_injective V).comp_left] at hh
  exact hh (baseChain_apply c s).symm

variable [DecidableEq V] {X : Set (Finset (Option V))}

/-- A cycle of the completion is fixed by its values off the apex. -/
theorem Away.eq_of_baseChain_eq {c c' : (Fin (n + 1) → Option V) →₀ ℤ} (h : IsCycle X c)
    (h' : IsCycle X c') (e : baseChain c = baseChain c') : c = c' := by
  classical
  have hbase : baseCycle (c : (Fin (n + 1) → Option V) → ℤ) = baseCycle ⇑c' :=
    funext fun s => by
      show c (some ∘ s) = c' (some ∘ s)
      rw [← baseChain_apply, ← baseChain_apply, e]
  refine Finsupp.ext fun g => ?_
  by_cases hg : ∀ i, (g i).isSome
  · obtain ⟨t, rfl⟩ : ∃ t, some ∘ t = g :=
      ⟨fun i => (g i).get (hg i), funext fun i => Option.some_get (hg i)⟩
    exact congrFun hbase t
  simp only [not_forall, Option.not_isSome_iff_eq_none] at hg
  obtain ⟨i, hi⟩ := hg
  by_cases hinj : Injective g
  swap
  · rw [h.eq_zero_of_not_injective hinj, h'.eq_zero_of_not_injective hinj]
  set τ := Equiv.swap (0 : Fin (n + 1)) i
  have hsome : ∀ k : Fin n, (g (τ k.succ)).isSome := fun k => by
    rw [Option.isSome_iff_ne_none, ← hi]
    exact fun e => Fin.succ_ne_zero k
      (τ.injective ((hinj e).trans (Equiv.swap_apply_left 0 i).symm))
  have hgτ : g ∘ τ = Fin.cons none (some ∘ fun k => (g (τ k.succ)).get (hsome k)) :=
    funext (Fin.cases (by simp [τ, hi]) fun k => by simp)
  have key := (finsum_baseCycle_cons (isTopCycle_coe h) _).symm.trans
    ((congrArg (fun (w : (Fin (n + 1) → V) → ℤ) =>
        ∑ᶠ x, w (Fin.cons x fun k => (g (τ k.succ)).get (hsome k))) hbase).trans
      (finsum_baseCycle_cons (isTopCycle_coe h') _))
  rw [neg_inj, ← hgτ, h.apply_perm, h'.apply_perm] at key
  exact mul_left_cancel₀ (Units.ne_zero (Equiv.Perm.sign τ)) key

/-- A relative cycle extends to a chain of the completion. -/
theorem Away.exists_coneChain {P : Set V} {K : Set (Finset V)} (hK : Pachner.IsFiniteComplex K)
    {z : (Fin (n + 1) → V) →₀ ℤ} (hz : IsRelativeCycle P n K z) :
    ∃ C, IsCycle (coned P K) C ∧ baseChain C = z ∧ ⇑C = coneCycle ⇑z :=
  ⟨_, (hz.isTopCycle_coneCycle hK).isCycle_ofSupportFinite, Finsupp.ext fun s => by
    rw [baseChain_apply, Finsupp.ofSupportFinite_coe, coneCycle_some],
    Finsupp.ofSupportFinite_coe⟩

/-- A cycle of a folded complex is moved to the cycle of the image with the pushed values. -/
theorem signedMoves_of_folds [Infinite V] {P : Finset V} {K U : Set (Finset V)} {f : V → V}
    (hf : Folds P U f) (hU : Pachner.IsFiniteComplex U) (hK : Pachner.IsFiniteComplex K)
    (hn : 1 ≤ n) (e : Pachner.rename f U = K)
    (hspheres : SphereLinks none (n + 1) (coned (P : Set V) K))
    {C₁ C : (Fin (n + 1) → Option V) →₀ ℤ} (hC₁ : IsCycle (coned (P : Set V) U) C₁)
    (hC : IsCycle (coned (P : Set V) K) C) (hb : push f (baseChain C₁) = baseChain C) :
    SignedMoves none n (coned (P : Set V) U, C₁) (coned (P : Set V) K, C) ∧
      SphereLinks none (n + 1) (coned (P : Set V) U) := by
  have hch : RelChain P K U := (e ▸ hf.relChain hU : _).symm
  have hl := (hch.moves hK hn hspheres).sphereLinks hspheres
  have hcyc := hf.isCycle_push hU hC₁
  rw [e] at hcyc
  have heq : push (Option.map f) C₁ = C :=
    eq_of_baseChain_eq hcyc hC ((baseChain_push_map f C₁).trans hb)
  have hm := (hf.carriesPush hU hn hl).2.1 C₁ hC₁
  rw [e, heq] at hm
  exact ⟨hm, hl⟩

end Chains

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) 1 W]
  {o : Manifold.Orientation (𝓡∂ (m + 1)) W} {T U : TriangulationB W}
  {V : Type*} [DecidableEq V]

open Classical in
/-- The chain of fundamental signs is a relative cycle for the vertices on the boundary. -/
theorem isRelativeCycle_push_signedTuples {B : Finset (Fin T.numVertices)}
    (hB : IsBoundaryVertexSet (m := m) T B) {ε : T.Simplex (m + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (φ : Fin T.numVertices ↪ V) :
    IsRelativeCycle ↑(B.image φ) (m + 1) (Pachner.rename φ (baseFaces T.complex))
      (push φ (signedTuples T ε)) := by
  have h := isOrientation_push_signedTuples (φ := φ) (B := {b | b ⊆ B.image φ}) (ε := ε)
    fun t ht => by
      let b : stdSimplex ℝ (Fin (m + 1)) := stdSimplex.barycenter
      refine sum_face_sign_eq_zero hε t (b := b)
        (((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => ht ?_)
      refine Finset.image_subset_image fun i hi => ?_
      obtain ⟨k, rfl⟩ : ∃ k, t.vertex k = i := by
        have := (Finset.range_orderEmbOfFin t.1 t.2.2).symm ▸ (Finset.mem_coe.2 hi)
        exact this
      refine (hB _).1 h _ ?_
      show (stdSimplex.map t.vertex b : Fin T.numVertices → ℝ) (t.vertex k) ≠ 0
      rw [t.map_vertex_apply]
      show b.1 k ≠ 0
      simp [b, stdSimplex.barycenter_apply, Nat.cast_add_one_ne_zero]
  exact ⟨h.mem_of_ne_zero, h.finite, h.alternating, fun g hg => h.boundary g fun hgB => hg <| by
    rintro _ ⟨i, rfl⟩
    exact Finset.mem_coe.2 (hgB (Finset.mem_image_of_mem g (Finset.mem_univ i)))⟩

open Classical in
/-- The completion at a boundary of vertices has spheres as links off the apex. -/
theorem sphereLinks_coned_rename [Infinite V] (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    {B : Finset (Fin T.numVertices)} (hB : IsBoundaryVertexSet (m := m) T B)
    (φ : Fin T.numVertices ↪ V) :
    SphereLinks none (m + 1 + 1)
      (coned (↑(B.image φ)) (Pachner.rename φ (baseFaces T.complex))) := by
  have h := (hB.isBoundarySet.isFilling hT φ).sphereLinks_capped
  refine (?_ : _ = coned (↑(B.image φ)) (Pachner.rename φ (baseFaces T.complex))) ▸ h
  ext s
  refine and_congr_right fun hs => imp_congr_right fun _ => ?_
  obtain ⟨t, ht, he⟩ := hs
  have he' : t.image φ = Finset.eraseNone s := he
  constructor
  · rintro ⟨t', ht', he'' : t'.image φ = _⟩
    rw [← he'', Finset.coe_subset]
    rcases ht'.2 with rfl | h'
    · simp
    · exact Finset.image_subset_image h'
  · intro hsub
    refine ⟨t, ⟨ht, Or.inr fun i hi => ?_⟩, he⟩
    exact (φ.injective.mem_finset_image).1
      (Finset.coe_subset.1 hsub (he' ▸ Finset.mem_image_of_mem φ hi))

variable [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]

open Classical in
/-- The projection of a collared triangulation carries the chain of fundamental signs to the old
one. -/
theorem push_collar_signedTuples {S : TriangulationB Y} (hS : S.IsOfClass (𝓡 m) 1)
    {j : PrismSpace m Y → W} {σ : W → W} {ι : Fin S.numVertices → Fin T.numVertices}
    {π : Equiv.Perm (Fin T.numVertices)}
    {g₀ : Fin (S.numVertices + S.numVertices) → Fin U.numVertices}
    {g₁ : Fin T.numVertices → Fin U.numVertices}
    (hA : IsAmalgam (T₀ := prismCylinder (m := m) S) (T₁ := T.reindex π) U j σ
      (Fin.natAdd S.numVertices) (fun u => π (ι u)) g₀ g₁)
    (h : IsCollared S.complex T.complex U.complex ι g₀ (g₁ ∘ π))
    (hT : T.IsOfClass (𝓡∂ (m + 1)) 1) (hU : U.IsOfClass (𝓡∂ (m + 1)) 1)
    (hσ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 σ) (hσinj : Injective σ)
    (ho : ∀ y, o.PreservesAt o σ y) {ε : T.Simplex (m + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) {ε₁ : U.Simplex (m + 1) → ℤˣ}
    (hε₁ : Manifold.IsFundamentalCycle o (U.signedChain ε₁)) {φ : Fin T.numVertices ↪ V}
    {θ : Fin U.numVertices ↪ V} {f : V → V}
    (hf : Folds (Finset.univ.image (φ ∘ ι)) (Pachner.rename θ (baseFaces U.complex)) f)
    (hθ : ∀ u, θ (g₀ (Fin.castAdd S.numVertices u)) = φ (ι u))
    (hfθ : ∀ b, f (θ (g₁ (π b))) = φ b) :
    push f (push θ (signedTuples U ε₁)) = push φ (signedTuples T ε) := by
  have : IsManifold (𝓡 m) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have hbot : ∀ u, f (θ (g₀ (Fin.castAdd S.numVertices u))) = φ (ι u) := fun u => by
    rw [hθ]
    refine hf.apply_eq_self (Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩) ?_
    refine ⟨{g₀ (Fin.castAdd S.numVertices u)}, Or.inr (U.singleton_mem _), ?_⟩
    show Finset.image θ {g₀ (Fin.castAdd S.numVertices u)} = {φ (ι u)}
    rw [Finset.image_singleton, hθ]
  have hall : ∀ v, ∃ b, f (θ v) = φ b := fun v => by
    rcases h.cover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · induction a using Fin.addCases with
      | left u => exact ⟨_, hbot u⟩
      | right u => exact ⟨_, (congrArg (f ∘ θ) (h.comm u)).trans (hfθ _)⟩
    · exact ⟨b, hfθ b⟩
  choose ρ hρ using hall
  have hρb : ∀ b, ρ (g₁ (π b)) = b := fun b => φ.injective ((hρ _).symm.trans (hfθ b))
  have hρ₀ : ∀ a, ρ (g₀ a) = ι (prismProj S.numVertices a) := fun a => by
    induction a using Fin.addCases with
    | left u => rw [prismProj_castAdd]; exact φ.injective ((hρ _).symm.trans (hbot u))
    | right u => rw [prismProj_natAdd, h.comm u]; exact hρb (ι u)
  rw [push_push, show f ∘ θ = φ ∘ ρ from funext hρ, ← push_push]
  refine congrArg (push φ) (push_eq_signedTuples_of_piece (g := g₁ ∘ π) hρb (fun g hg hgm => ?_)
    fun s hs hcard => ?_)
  · exact signedTuples_piece hT hU finrank_euclideanSpace_fin hε hε₁ π hA.strictMono₁ hA.mem₁
      hA.apply₁ hσ hσinj (fun y _ => ho y) hg hgm
  · rcases (h.mem_iff s).1 hs with ⟨t, ht, rfl⟩ | h'
    swap
    · exact h'
    rw [Finset.image_image, show ρ ∘ g₀ = ι ∘ prismProj S.numVertices from funext hρ₀,
      ← Finset.image_image] at hcard
    have h1 := Finset.card_image_le (s := t.image (prismProj S.numVertices)) (f := ι)
    have h2 := hS.card_le (fun _ => BoundarylessManifold.isInteriorPoint) ht.1
    rw [finrank_euclideanSpace_fin] at h2
    omega

variable [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W] [CompactSpace W] [CompactSpace Y]

open Classical in
/-- **Oriented relative invariance.** Two triangulations of class `C¹` of a compact oriented
manifold whose boundary carries one triangulation as a full subcomplex in each are joined by
bistellar moves of their completions away from the apex, which carry the fundamental signs. -/
theorem signedMoves_of_fullBoundary {V : Type} [DecidableEq V] [Infinite V]
    {c : EuclideanHalfSpace 1 × Y → W}
    (hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hc : Injective c)
    (hbd : (𝓡∂ (m + 1)).boundary W = c '' {p | halfLineCoord p.1 = 0})
    {S : TriangulationB Y} (hS : S.IsOfClass (𝓡 m) 1)
    {T T' : TriangulationB W} (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    (hT' : T'.IsOfClass (𝓡∂ (m + 1)) 1)
    {ι : Fin S.numVertices → Fin T.numVertices} {ι' : Fin S.numVertices → Fin T'.numVertices}
    (hι : Injective ι) (hι' : Injective ι') (hfull : ∀ s, s.image ι ∈ T.faces ↔ s ∈ S.faces)
    (hfull' : ∀ s, s.image ι' ∈ T'.faces ↔ s ∈ S.faces)
    (happly : ∀ (y : S.complex.stdRealization) (z : T.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (ι v) = (y : Fin S.numVertices → ℝ) v) →
        T.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph y))
    (happly' : ∀ (y : S.complex.stdRealization) (z : T'.complex.stdRealization),
      (∀ v, (z : Fin T'.numVertices → ℝ) (ι' v) = (y : Fin S.numVertices → ℝ) v) →
        T'.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph y))
    (φ : Fin T.numVertices ↪ V) (φ' : Fin T'.numVertices ↪ V) (hφ : ∀ u, φ (ι u) = φ' (ι' u))
    {ε : T.Simplex (m + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    {ε' : T'.Simplex (m + 1) → ℤˣ} (hε' : Manifold.IsFundamentalCycle o (T'.signedChain ε')) :
    SignedMoves none (m + 1)
      (coned (↑(Finset.univ.image (φ ∘ ι))) (Pachner.rename φ (baseFaces T.complex)),
        coneCycle (push φ (signedTuples T ε)))
      (coned (↑(Finset.univ.image (φ ∘ ι))) (Pachner.rename φ' (baseFaces T'.complex)),
        coneCycle (push φ' (signedTuples T' ε'))) := by
  have : IsManifold (𝓡 m) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  rcases isEmpty_or_nonempty W with hW | hW
  · have : IsEmpty T.complex.stdRealization := T.toHomeomorph.toEquiv.isEmpty
    have : IsEmpty T'.complex.stdRealization := T'.toHomeomorph.toEquiv.isEmpty
    have e : ∀ {R : TriangulationB W}, IsEmpty R.complex.stdRealization →
        ∀ (ψ : Fin R.numVertices ↪ V) (δ : R.Simplex (m + 1) → ℤˣ),
        Pachner.rename ψ (baseFaces R.complex) = {∅} ∧
          push ψ (signedTuples R δ) = 0 := fun {R} hR ψ δ => by
      have hno : ∀ s, s ∉ R.faces := fun s hs => by
        obtain ⟨y, -, -⟩ := TriangulationB.exists_barycentre (T := R) hs
        exact hR.false y
      refine ⟨?_, ?_⟩
      · ext t
        constructor
        · rintro ⟨s, hs | hs, rfl⟩
          exacts [by simp [hs], absurd hs (hno s)]
        · rintro rfl
          exact ⟨∅, Or.inl rfl, Finset.image_empty _⟩
      · rw [show signedTuples R δ = 0 from Finsupp.ext fun g =>
          by_contra fun hne => hno _ (mem_of_signedTuples_ne_zero hne).2]
        exact Finsupp.mapDomain_zero
    rw [(e ‹_› φ ε).1, (e ‹_› φ ε).2, (e ‹_› φ' ε').1, (e ‹_› φ' ε').2]
    exact .refl
  obtain ⟨j, σ, π, π', U, U', g₀, g₀', g₁, g₁', hA, hA', hU, hU', ⟨hσ, hσinj, hσo⟩, hbot, hbot',
      g, cc, hcc, hH, hfix⟩ :=
    exists_plHomeomorph_collared hloc hc hbd hS hT hT' hι hι' (fun s hs => (hfull s).2 hs)
      (fun s hs => (hfull' s).2 hs) happly happly'
  have h := isCollared_of_isAmalgam hA hι hfull
  have h' := isCollared_of_isAmalgam hA' hι' hfull'
  set P := Finset.univ.image (φ ∘ ι) with hPdef
  have hP : Finset.univ.image (φ' ∘ ι') = P := Finset.image_congr fun u _ => (hφ u).symm
  have hfan := hasBoundaryFan_range hbd hT hι hfull happly φ
  have hfan' := hasBoundaryFan_range hbd hT' hι' hfull' happly' φ'
  obtain ⟨θ, f, hθ, hθP, hfθ, hf, ef⟩ := exists_folds_collar h φ hfan
  obtain ⟨θ', f', hθ', hθP', hfθ', hf', ef'⟩ := exists_folds_collar h' φ' hfan'
  rw [hP] at hθP' hf'
  have hfin : ∀ {k : ℕ} (X : AbstractSimplicialComplex (Fin k)) (η : Fin k ↪ V),
      Pachner.IsFiniteComplex (Pachner.rename η (baseFaces X)) := fun X η =>
    (isFiniteComplex_of_isComplex
      (PreAbstractSimplicialComplex.isComplex_baseFaces X)).rename η
  -- the fundamental chains of the collared forms
  obtain ⟨ε₁, hε₁⟩ := hU.exists_signedChain_isFundamentalCycle o (d := m)
    finrank_euclideanSpace_fin
  obtain ⟨ε₁', hε₁'⟩ := hU'.exists_signedChain_isFundamentalCycle o (d := m)
    finrank_euclideanSpace_fin
  set i₀ := g₀ ∘ Fin.castAdd S.numVertices
  set i₀' := g₀' ∘ Fin.castAdd S.numVertices
  have hi₀ : Injective i₀ := h.injective₀.comp (Fin.castAdd_injective _ _)
  have hi₀' : Injective i₀' := h'.injective₀.comp (Fin.castAdd_injective _ _)
  have hBU := isBoundaryVertexSet_range hbd hi₀ (mem_iff_of_collar h) fun y z hz =>
    hbot y z (eq_extend_of_comp_eq hi₀ y z hz)
  have hBU' := isBoundaryVertexSet_range hbd hi₀' (mem_iff_of_collar h') fun y z hz =>
    hbot' y z (eq_extend_of_comp_eq hi₀' y z hz)
  have hPU : (Finset.univ.image i₀).image θ = P :=
    Finset.image_image.trans (Finset.image_congr fun u _ => hθ u)
  have hPU' : (Finset.univ.image i₀').image θ' = P :=
    Finset.image_image.trans ((Finset.image_congr fun u _ => hθ' u).trans hP)
  have hB := isBoundaryVertexSet_range hbd hι hfull happly
  have hB' := isBoundaryVertexSet_range hbd hι' hfull' happly'
  have hPT : (Finset.univ.image ι).image φ = P := Finset.image_image
  have hPT' : (Finset.univ.image ι').image φ' = P := Finset.image_image.trans hP
  have hz := hPT ▸ isRelativeCycle_push_signedTuples hB hε φ
  have hz' := hPT' ▸ isRelativeCycle_push_signedTuples hB' hε' φ'
  obtain ⟨C, hC, hCb, hCc⟩ := exists_coneChain (hfin T.complex φ) hz
  obtain ⟨C', hC', hCb', hCc'⟩ := exists_coneChain (hfin T'.complex φ') hz'
  obtain ⟨C₁, hC₁, hC₁b, -⟩ := exists_coneChain (hfin U.complex θ)
    (hPU ▸ isRelativeCycle_push_signedTuples hBU hε₁ θ)
  obtain ⟨C₁', hC₁', hC₁b', -⟩ := exists_coneChain (hfin U'.complex θ')
    (hPU' ▸ isRelativeCycle_push_signedTuples hBU' hε₁' θ')
  -- down to the collared forms
  have hσ1 : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 σ := hσ.of_le (by simp)
  obtain ⟨hm₁, hl₁⟩ := signedMoves_of_folds hf (hfin U.complex θ) (hfin T.complex φ)
    (Nat.succ_pos m) ef (by have := sphereLinks_coned_rename hT hB φ; rwa [hPT] at this) hC₁ hC (by
      rw [hC₁b, hCb]
      exact push_collar_signedTuples hS hA h hT hU hσ1 hσinj (hσo o) hε hε₁ hf hθ hfθ)
  obtain ⟨hm₁', hl₁'⟩ := signedMoves_of_folds hf' (hfin U'.complex θ') (hfin T'.complex φ')
    (Nat.succ_pos m) ef' (by have := sphereLinks_coned_rename hT' hB' φ'; rwa [hPT'] at this)
    hC₁' hC' (by
      rw [hC₁b', hCb']
      exact push_collar_signedTuples hS hA' h' hT' hU' hσ1 hσinj (hσo o) hε' hε₁' (hP.symm ▸ hf')
        hθ' hfθ')
  -- across the common subdivision
  have hlinkT := isConeable_link_of_fan φ fun v hv => by
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hv
    obtain rfl : ι u = v := φ.injective hu
    exact hfan u
  have hlinkT' := isConeable_link_of_fan (P := P) φ' fun v hv => by
    rw [← hP] at hv
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hv
    obtain rfl : ι' u = v := φ'.injective hu
    exact hP ▸ hfan' u
  have hne : ∀ R : TriangulationB W, Nonempty (Fin R.numVertices) := fun R => by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simpa using (realization_subset_stdSimplex R.complex (R.toHomeomorph.symm hW.some).2).2
  have := hne U
  have := hne U'
  obtain ⟨z, χ, χ', p, C₂, hcar, hzC, hzC₂, hC₂, hm₂⟩ :=
    exists_isCarriedChain (P := P) (n := m + 1) (Nat.succ_pos m) θ θ' g
      (fun x hx => image_support_eq_of_collar h h' θ θ'
        (fun u => (hθ u).trans ((hφ u).trans (hθ' u).symm)) (fun v => (hθP v).1)
        (fun v => (hθP' v).1) g (fun y hy => hfix ⟨y, hy⟩) hx)
      (((ef ▸ hf.relChain (hfin U.complex θ) : _).symm).isConeable_link hlinkT)
      (((ef' ▸ hf'.relChain (hfin U'.complex θ') : _).symm).isConeable_link hlinkT')
      (fun b hb => by
        obtain ⟨⟨s, hs, rfl⟩, hbP⟩ := hb
        rcases hs with rfl | hs
        · simp
        rw [Finset.card_image_of_injective _ θ.injective]
        have hsub : ∀ v ∈ s, ∃ u, i₀ u = v := fun v hv =>
          (hθP v).1 (hbP (Finset.mem_image_of_mem θ hv))
        let r := Finset.univ.filter fun u => i₀ u ∈ s
        have hr : r.image i₀ = s := Finset.ext fun v => by
          simp only [r, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun hv =>
            let ⟨u, e⟩ := hsub v hv; ⟨u, e.symm ▸ hv, e⟩⟩
        have hrS : r ∈ S.faces := (mem_iff_of_collar h r).1 (hr.symm ▸ hs)
        have h2 := hS.card_le (fun _ => BoundarylessManifold.isInteriorPoint) hrS
        rw [finrank_euclideanSpace_fin] at h2
        rw [← hr, Finset.card_image_of_injective _ hi₀]
        exact h2)
      hl₁ hC₁
  have hinjθ : Injective (push θ : ((Fin (m + 1 + 1) → Fin U.numVertices) →₀ ℤ) → _) :=
    Finsupp.mapDomain_injective θ.injective.comp_left
  have hχ : push χ z = signedTuples U ε₁ := hinjθ (hzC.trans hC₁b)
  have hbdry : ∀ {R : TriangulationB W} {η : Fin R.numVertices ↪ V}
      {i : Fin S.numVertices → Fin R.numVertices}
      (_ : IsBoundaryVertexSet (m := m) R (Finset.univ.image i))
      (_ : ∀ v, η v ∈ P → ∃ u, i u = v) {b : Finset (Fin R.numVertices)}, b.image η ⊆ P →
      ∀ y : R.complex.stdRealization, (y : Fin R.numVertices → ℝ) ∈ closedFace b →
        R.toHomeomorph y ∈ (𝓡∂ (m + 1)).boundary W :=
    fun {R η i} hR hηP {b} hbP y hy => (hR y).2 fun v hv => by
      by_cases hvb : v ∈ b
      · obtain ⟨u, rfl⟩ := hηP v (hbP (Finset.mem_image_of_mem _ hvb))
        exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      · exact absurd (hy.2 v hvb) hv
  have hχ' : push χ' z = signedTuples U' ε₁' :=
    push_eq_signedTuples_of_homotopicRel hε₁ hε₁' hcar.mapDomain_swap (q := g.toFun ∘ p)
      hcar.placed hcar.placed'
      (fun r hr => (hcar.boundary r hr).imp fun b hb =>
        ⟨hbdry hBU (fun v => (hθP v).1) hb.1, hb.2⟩)
      (fun r hr => (hcar.boundary' r hr).imp fun b hb =>
        ⟨hbdry hBU' (fun v => (hθP' v).1) hb.1, hb.2⟩)
      cc (fun s hs x y hy => by rw [hcc, hy]; exact hcar.linear s hs x) hH hχ
  have hC₂₁ : C₂ = C₁' := eq_of_baseChain_eq hC₂ hC₁' (by rw [← hzC₂, hC₁b', hχ'])
  subst hC₂₁
  have hall := (hm₁.symm.trans hm₂).trans hm₁'
  rwa [hCc, hCc'] at hall

open Classical in
/-- **Oriented relative invariance for bordisms.** Two triangulated bordisms with full ends over
the same ordered triangulations, named alike on the ends, have completions joined by bistellar
moves away from the apex that carry the orientations. -/
theorem BordismTriangulation.IsFull.signedMoves {V : Type} [DecidableEq V] [Infinite V]
    {X Z : BordismB.ClosedOrientedManifold m} {B : BordismB X Z} {τ₁ : OrderedTriangulation X}
    {τ₂ : OrderedTriangulation Z} {t t' : BordismTriangulation B τ₁ τ₂} (ht : t.IsFull)
    (ht' : t'.IsFull) (φ : Fin t.toTriangulation.numVertices ↪ V)
    (φ' : Fin t'.toTriangulation.numVertices ↪ V) (hin : ∀ u, φ (t.inVertex u) = φ' (t'.inVertex u))
    (hout : ∀ u, φ (t.outVertex u) = φ' (t'.outVertex u)) :
    SignedMoves none (m + 1)
      (coned (↑(Finset.univ.image (φ ∘ ht.toFullEnds.endsVertex)))
          (Pachner.rename φ (baseFaces t.toTriangulation.complex)),
        coneCycle (push φ (signedTuples t.toTriangulation t.sign)))
      (coned (↑(Finset.univ.image (φ ∘ ht.toFullEnds.endsVertex)))
          (Pachner.rename φ' (baseFaces t'.toTriangulation.complex)),
        coneCycle (push φ' (signedTuples t'.toTriangulation t'.sign))) :=
  signedMoves_of_fullBoundary
    (isLocalDiffeomorph_elimCollar B.isLocalDiffeomorph_inCollar B.isLocalDiffeomorph_outCollar)
    (injective_endsCollar B) (boundary_eq_endsCollar B)
    (isOfClass_sum τ₁.isOfClass τ₂.isOfClass) t.isOfClass t'.isOfClass
    ht.toFullEnds.injective_endsVertex ht'.toFullEnds.injective_endsVertex
    ht.toFullEnds.image_endsVertex_mem_iff ht'.toFullEnds.image_endsVertex_mem_iff
    ht.toFullEnds.apply_endsVertex ht'.toFullEnds.apply_endsVertex φ φ'
    (fun u => by
      induction u using Fin.addCases with
      | left a =>
        rw [FullEndsTriangulation.endsVertex_castAdd, FullEndsTriangulation.endsVertex_castAdd]
        exact hin a
      | right b =>
        rw [FullEndsTriangulation.endsVertex_natAdd, FullEndsTriangulation.endsVertex_natAdd]
        exact hout b)
    t.isFundamentalCycle t'.isFundamentalCycle

end DefectTQFT

end
