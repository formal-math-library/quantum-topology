/-
The values along a bistellar move with a new vertex.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.MoveSigns
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.MoveStar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.MoveWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.StarValue

/-!
# Moves with a new vertex

A move that puts a new vertex, the last one, into a tetrahedron gives the subdivision at its
centre, counted in another order.  The map is multiplied by `φ⁻²` and the new inner vertex has
the weight `φ²`, so the values stay.

## Main results

* `FieldTheoryResults.Orbifold.vertexFactor_new`: the weight of the new vertex.
* `FieldTheoryResults.Orbifold.exists_new_simplices`, `FieldTheoryResults.Orbifold.exists_reindex_new`: the subdivision.
* `FieldTheoryResults.Orbifold.stateSet_move_new`: the values stay.
-/

open Function Set
open CategoryTheory MonoidalCategory DefectTQFT TensorCat DGGPR
open DefectTQFT.Away (Agree)
open DefectTQFT.ModelBall (point toCentre)
open Canon.Stellar (push)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C]

/-- **A new inner vertex multiplies the weight by `φ²`.** -/
theorem vertexFactor_new [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
    {p q : NamedTriangulation W ℕ} {A₀ Q : Finset ℕ} (hex : p.IsExchangeOf q A₀ Q)
    (hA2 : 1 < A₀.card) {a : ℕ} (hQ : Q = {a})
    (hbd : ∀ z, (∀ b ∈ A₀, p.coord z b ≠ 0) →
      p.T.toHomeomorph z ∉ (𝓡∂ (2 + 1)).boundary W)
    (ha : ∃ j, q.name j = a) :
    vertexFactor D q.T = ((D.phi ^ 2 : kˣ) : k) * vertexFactor D p.T := by
  classical
  obtain ⟨j₀, hj₀⟩ := ha
  have hpq : ∀ i, ∃ j, q.name j = p.name i := fun i => by
    refine NamedTriangulation.singleton_mem_faces_iff.1 ?_
    rw [hex.faces_eq]
    exact ⟨fun h => by simpa using (Finset.card_le_card h).trans_lt' hA2,
      Or.inl (NamedTriangulation.singleton_mem_faces_iff.2 ⟨i, rfl⟩)⟩
  choose g hg using hpq
  have hnew : ∀ i, p.name i ≠ a := fun i hi => hex.exchange.not_mem (by
    rw [hQ, ← hi]
    exact NamedTriangulation.singleton_mem_faces_iff.2 ⟨i, rfl⟩)
  have hbij : Bijective fun o : Option (Fin p.T.numVertices) => o.elim j₀ g := by
    refine ⟨?_, fun j => ?_⟩
    · rintro (_ | i) (_ | i') e <;> simp only [Option.elim] at e
      · rfl
      · exact absurd ((hg i').symm.trans ((congrArg q.name e.symm).trans hj₀)) (hnew i')
      · exact absurd ((hg i).symm.trans ((congrArg q.name e).trans hj₀)) (hnew i)
      · rw [p.name.injective ((hg i).symm.trans ((congrArg q.name e).trans (hg i')))]
    · by_cases hj : q.name j = a
      · exact ⟨none, q.name.injective (hj₀.trans hj.symm)⟩
      · obtain ⟨i, hi⟩ := NamedTriangulation.singleton_mem_faces_iff.1
          (hex.mem_faces_of_not_subset (NamedTriangulation.singleton_mem_faces_iff.2 ⟨j, rfl⟩)
            fun h => hj (Finset.mem_singleton.1 (h (hQ ▸ Finset.mem_singleton_self a))).symm).1
        exact ⟨some i, q.name.injective ((hg i).trans hi)⟩
  have hsum : ∑ j, boundaryWeight q.T {j} = 2 + ∑ i, boundaryWeight p.T {i} := by
    rw [← hbij.sum_comp (fun j => boundaryWeight q.T {j}), Fintype.sum_option]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ =>
      boundaryWeight_congr hex.coincide (p.T.singleton_mem i) (q.T.singleton_mem (g i)) (by
        simp [hg i]))
    exact boundaryWeight_of_star (fun z hz => hex.notMem_of_star hbd z hz)
      (⟨{j₀}, q.T.singleton_mem j₀, by simp⟩ : q.T.Simplex 0) (by simp [hQ, hj₀])
  unfold vertexFactor
  rw [hsum, pow_add, Units.val_mul]

/-- **The tetrahedra of a move with a new last vertex**, and their signs. -/
theorem exists_new_simplices {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 3) W] [IsManifold (𝓡∂ 3) ∞ W] [IsManifold (𝓡∂ 3) 1 W]
    {o : Manifold.Orientation (𝓡∂ 3) W} {p q : NamedTriangulation W ℕ} {A₀ Q : Finset ℕ}
    (hex : p.IsExchangeOf q A₀ Q) (hadm : Pachner.IsAdmissible (some 4) p.faces A₀ Q)
    {v : Fin 5 ↪ ℕ} (hv : A₀ ∪ Q = Finset.univ.map v) (hQ : Q = {v 4})
    (hop : ∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j)
    (hoq : ∀ i j a b, q.name i = v a → q.name j = v b → a < b → i < j)
    (hbd : ∀ z, (∀ a ∈ A₀, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ (𝓡∂ 3).boundary W)
    {ε : p.T.Simplex 3 → ℤˣ} {ε' : q.T.Simplex 3 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle o (q.T.signedChain ε')) :
    A₀ = Finset.univ.map (Fin.castSuccEmb.trans v) ∧
      ∃ (sp : p.T.Simplex 3) (sq : Fin 4 → q.T.Simplex 3) (σ₀ : Bool),
        p.name ∘ sp.vertex = v ∘ Fin.castSucc ∧
        (∀ i, q.name ∘ (sq i).vertex = v ∘ i.castSucc.succAbove) ∧
        (ε sp == -1) = !σ₀ ∧ ∀ i : Fin 4, (ε' (sq i) == -1) = xor σ₀ (decide (Odd (i : ℕ))) := by
  classical
  have hcard := (hadm 4 rfl).1
  have hA4 : ∀ a, v a ∈ A₀ ↔ a ≠ 4 := fun a => by
    refine ⟨fun h e => Finset.disjoint_left.1 hex.exchange.disjoint h (by rw [hQ, e]; simp),
      fun h => (Finset.mem_union.1 (hv ▸ Finset.mem_map_of_mem v (Finset.mem_univ a))).resolve_right
        fun h' => h (v.injective (Finset.mem_singleton.1 (hQ ▸ h')))⟩
  have hA : A₀ = Finset.univ.map (Fin.castSuccEmb.trans v) := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
      exact (hA4 _).2 (Fin.castSucc_ne_last a)
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have : Q.card = 1 := by rw [hQ, Finset.card_singleton]
      omega
  obtain ⟨sp, hsp⟩ := p.exists_star_simplices hex.exchange hv
    (missing := ⟨fun _ : Fin 1 => 4, fun a b _ => Subsingleton.elim a b⟩) (fun l => by
      rw [hQ, Finset.mem_singleton, v.injective.eq_iff]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩) hop
  obtain ⟨sq, hsq⟩ := q.exists_star_simplices
    (hex.faces_eq ▸ hex.exchange.symm p.isFiniteComplex_faces) (by rw [Finset.union_comm, hv])
    (missing := Fin.castSuccEmb) (fun l => by
      rw [hA4]
      exact Fin.exists_castSucc_eq) hoq
  obtain ⟨σ₀, hσp, hσq⟩ := hex.exists_star_signs hadm hbd hε hε' hv
  exact ⟨hA, sp 0, sq, σ₀, (hsp 0).trans (congrArg (v ∘ ·) Fin.succAbove_last), hsq,
    (hσp (sp 0) 4 (hsp 0)).trans (by cases σ₀ <;> rfl), fun i => hσq (sq i) _ (hsq i)⟩

/-- **The subdivision at the centre, counted as the triangulation after the move.** -/
theorem exists_reindex_new {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] {B : Set W} [T2Space W]
    [CompactSpace W] {p q : NamedTriangulation W ℕ} {A₀ Q : Finset ℕ}
    (hex : p.IsExchangeOf q A₀ Q) (hadm : Pachner.IsAdmissible (some 4) p.faces A₀ Q)
    {v : Fin 5 ↪ ℕ} (hv : A₀ ∪ Q = Finset.univ.map v)
    (hA : A₀ = Finset.univ.map (Fin.castSuccEmb.trans v)) (hQ : Q = {v 4})
    {T Tq T' : TetraSystem W B} (num : p.T.Simplex 3 ≃ Fin T.card)
    (numq : q.T.Simplex 3 ≃ Fin Tq.card)
    (hcell : ∀ s y, T.cell (num s) y = s.toSingular y)
    (hcellq : ∀ s y, Tq.cell (numq s) y = s.toSingular y)
    {ε : p.T.Simplex 3 → ℤˣ} {ε' : q.T.Simplex 3 → ℤˣ}
    (hpos : ∀ s, T.positive (num s) = (ε s == -1))
    (hposq : ∀ s, Tq.positive (numq s) = (ε' s == -1))
    (hag : Agree A₀ Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')))
    {sp : p.T.Simplex 3} (hsp : p.name ∘ sp.vertex = v ∘ Fin.castSucc)
    {sq : Fin 4 → q.T.Simplex 3} (hsq : ∀ i, q.name ∘ (sq i).vertex = v ∘ i.castSucc.succAbove)
    {σ₀ : Bool} (hσp : (ε sp == -1) = !σ₀)
    (hσq : ∀ i : Fin 4, (ε' (sq i) == -1) = xor σ₀ (decide (Odd (i : ℕ))))
    {star : Fin 4 ↪ Fin T'.card} {other : {t : Fin T.card // t ≠ num sp} ↪ Fin T'.card}
    (hcov : ∀ t, t ∈ range star ∨ t ∈ range other) (hne : ∀ i t, star i ≠ other t)
    (hcstar : ∀ i y, T'.cell (star i) y = T.cell (num sp) (toCentre (point i.castSucc y)))
    (hpstar : ∀ i : Fin 4,
      T'.positive (star i) = xor (T.positive (num sp)) (decide (Even (i : ℕ))))
    (hcother : ∀ t, T'.cell (other t) = T.cell t)
    (hpother : ∀ t, T'.positive (other t) = T.positive t) :
    ∃ σ : Fin T'.card ≃ Fin Tq.card, TetraSystem.IsReindex T' Tq σ ∧
      (∀ i, numq.symm (σ (star i)) = sq i) ∧
      ∀ t, q.name ∘ (numq.symm (σ (other t))).vertex = p.name ∘ (num.symm t.1).vertex ∧
        ¬A₀ ⊆ (num.symm t.1).1.image p.name ∧
        ¬Q ⊆ (numq.symm (σ (other t))).1.image q.name := by
  classical
  have hK := p.isFiniteComplex_faces
  have hadmq : Pachner.IsAdmissible (some 4) q.faces Q A₀ := fun d hd =>
    ⟨by rw [Nat.add_comm, (hadm d hd).1], fun w h1 h2 hm => (hadm d hd).2 w h2 h1
      ((hex.exchange.union_mem_exchange_iff_of_disjoint hK h2 h1).1 (hex.faces_eq ▸ hm))⟩
  have hv' : Q ∪ A₀ = Finset.univ.map v := by rw [Finset.union_comm, hv]
  let four : Fin 1 ↪ Fin 5 := ⟨fun _ => 4, fun a b _ => Subsingleton.elim a b⟩
  have hfour : ∀ l, l ∈ range four ↔ v l ∈ Q := fun l => by
    rw [hQ, Finset.mem_singleton, v.injective.eq_iff]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  have hcs : ∀ l, l ∈ range Fin.castSuccEmb ↔ v l ∈ A₀ := fun l => by
    rw [hA, Finset.mem_map]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, Finset.mem_univ _, congrArg v ha⟩,
      fun ⟨a, _, ha⟩ => ⟨a, v.injective ha⟩⟩
  have hsp4 : ∀ _ : Fin 1, p.name ∘ sp.vertex = v ∘ (4 : Fin 5).succAbove := fun _ =>
    hsp.trans (congrArg (v ∘ ·) Fin.succAbove_last).symm
  have hfarA : ∀ t : {t : Fin T.card // t ≠ num sp}, ¬A₀ ⊆ (num.symm t.1).1.image p.name :=
    fun t hsub => by
      obtain ⟨_, ha⟩ := p.exists_eq_star (s := fun _ : Fin 1 => sp) (missing := four) hadm hv
        hfour hsp4 hsub
      exact t.2 ((num.apply_symm_apply t.1).symm.trans (congrArg num ha.symm))
  have hfar := fun t => hex.exists_simplex_right (num.symm t.1) (hfarA t)
  choose fq hfqn hfqQ using hfar
  have hQsq : ∀ i, Q ⊆ (sq i).1.image q.name := fun i => by
    rw [hQ, Finset.singleton_subset_iff, ← q.image_name_vertex, hsq]
    exact Finset.mem_image.2 ⟨Fin.last 3, Finset.mem_univ _, congrArg v
      (by fin_cases i <;> rfl)⟩
  have hAsp : A₀ ⊆ sp.1.image p.name := by
    rw [hA, ← p.image_name_vertex, hsp, Finset.map_eq_image]
    exact subset_rfl
  have hF : Bijective (Sum.elim star other) := by
    refine ⟨star.injective.sumElim other.injective hne, fun t => ?_⟩
    rcases hcov t with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr s, rfl⟩
  have hF' : Bijective (Sum.elim sq fq) := by
    refine ⟨Function.Injective.sumElim (fun i i' h => ?_) (fun t t' h => ?_) fun i t h =>
      hfqQ t (h ▸ hQsq i), fun r => ?_⟩
    · exact Fin.castSucc_injective _ (Fin.succAbove_left_injective (funext fun j =>
        v.injective (congrFun ((hsq i).symm.trans ((congrArg (fun s : q.T.Simplex 3 =>
          ⇑q.name ∘ ⇑s.vertex) h).trans (hsq i'))) j)))
    · exact Subtype.ext (num.symm.injective
        (p.eq_of_name_comp_eq ((hfqn t).symm.trans ((congrArg (fun s : q.T.Simplex 3 =>
          ⇑q.name ∘ ⇑s.vertex) h).trans (hfqn t')))))
    · by_cases hr : Q ⊆ r.1.image q.name
      · obtain ⟨i, hi⟩ := q.exists_eq_star hadmq hv' hcs hsq hr
        exact ⟨Sum.inl i, hi⟩
      · obtain ⟨s, hs, hsA⟩ := hex.exists_simplex_left r hr
        refine ⟨Sum.inr ⟨num s, fun e => hsA (num.injective e ▸ hAsp)⟩, q.eq_of_name_comp_eq ?_⟩
        rw [show Sum.elim sq fq (Sum.inr _) = fq _ from rfl, hfqn, Equiv.symm_apply_apply, hs]
  let σ : Fin T'.card ≃ Fin Tq.card :=
    (Equiv.ofBijective _ hF).symm.trans ((Equiv.ofBijective _ hF').trans numq)
  have hσ : ∀ x, σ (Sum.elim star other x) = numq (Sum.elim sq fq x) := fun x => by
    show numq (Sum.elim sq fq ((Equiv.ofBijective _ hF).symm (Sum.elim star other x))) = _
    rw [Equiv.ofBijective_symm_apply_apply]
  have hsign : ∀ t, ε' (fq t) = ε (num.symm t.1) := fun t => by
    have h₁ := hag (q.name ∘ (fq t).vertex) (fun h => hfarA t ?_)
      (by rw [q.image_name_vertex]; exact hfqQ t)
    · rw [show q.name ∘ (fq t).vertex = p.name ∘ (num.symm t.1).vertex ∘
          (1 : Equiv.Perm (Fin 4)) from hfqn t, push_signedTuples_vertex_comp,
        show p.name ∘ (num.symm t.1).vertex ∘ (1 : Equiv.Perm (Fin 4)) =
          q.name ∘ (fq t).vertex ∘ (1 : Equiv.Perm (Fin 4)) from (hfqn t).symm,
        push_signedTuples_vertex_comp] at h₁
      exact Units.ext (by simpa using h₁)
    · rwa [hfqn, p.image_name_vertex] at h
  refine ⟨σ, fun x => ?_, fun i => numq.symm_apply_eq.2 (hσ (Sum.inl i)), fun t => ?_⟩
  · obtain ⟨x, rfl⟩ := hF.2 x
    rw [hσ]
    refine ⟨ContinuousMap.ext fun y => ?_, ?_⟩
    · rw [hcellq]
      rcases x with i | t
      · refine (hex.toSingular_star_new hA hQ hsp (fun i => hsq i) i y).trans ?_
        rw [Sum.elim_inl, hcstar, hcell]
      · rw [Sum.elim_inr, Sum.elim_inr, hcother, ← num.apply_symm_apply t.1, hcell]
        exact DFunLike.congr_fun (q.toSingular_eq_of_names hex.coincide.symm (hfqn t)) y
    · rw [hposq]
      rcases x with i | t
      · rw [Sum.elim_inl, Sum.elim_inl, hpstar, hpos, hσp, hσq i]
        fin_cases i <;> cases σ₀ <;> decide
      · rw [Sum.elim_inr, Sum.elim_inr, hpother, hsign, ← hpos, num.apply_symm_apply]
  · rw [show numq.symm (σ (other t)) = fq t from numq.symm_apply_eq.2 (hσ (Sum.inr t))]
    exact ⟨hfqn t, hfarA t, hfqQ t⟩

variable [IsAlgClosed k] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} (hθ : TensorCat.IsModular k θ)
  (hr : r ^ 2 = TensorCat.premodularDim k θ)
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {p q : NamedTriangulation V.carrier ℕ} {A₀ Q : Finset ℕ} {ε : p.T.Simplex 3 → ℤˣ}
  {ε' : q.T.Simplex 3 → ℤˣ}

include hr in
/-- **A move with a new last vertex keeps the values.** -/
theorem stateSet_move_new (hfree : IsWeightFree D Z)
    (hpillow : ∀ σ, HasWeightedPillow D hθ.1.2 σ) (hball : ∀ σ, HasWeightedBall D hθ.1.2 σ {1, 4})
    (hex : p.IsExchangeOf q A₀ Q) (hadm : Pachner.IsAdmissible (some 4) p.faces A₀ Q)
    {v : Fin 5 ↪ ℕ} (hv : A₀ ∪ Q = Finset.univ.map v) (hQ : Q = {v 4})
    (hop : ∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j)
    (hoq : ∀ i j a b, q.name i = v a → q.name j = v b → a < b → i < j)
    (hbd : ∀ z, (∀ a ∈ A₀, p.coord z a ≠ 0) →
      p.T.toHomeomorph z ∉ (𝓡∂ (2 + 1)).boundary V.carrier)
    (hε : Manifold.IsFundamentalCycle V.orientation (p.T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle V.orientation (q.T.signedChain ε'))
    (hag : Agree A₀ Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')))
    (n : ℤ) (h : Fin p.T.numVertices → Fin p.T.numVertices → PUnit.{1})
    (h' : Fin q.T.numVertices → Fin q.T.numVertices → PUnit.{1}) :
    stateSet D Z V n q.T ε' h' = stateSet D Z V n p.T ε h := by
  classical
  obtain ⟨hA, sp, sq, σ₀, hsp, hsq, hσp, hσq⟩ :=
    exists_new_simplices hex hadm hv hQ hop hoq hbd hε hε'
  have hA2 : 1 < A₀.card := by simp [hA]
  let four : Fin 1 ↪ Fin 5 := ⟨fun _ => 4, fun a b _ => Subsingleton.elim a b⟩
  have hnew : ∃ j, q.name j = v 4 :=
    ⟨_, (congrFun (hsq 0) (Fin.last 3)).trans (congrArg v (by rfl))⟩
  suffices key : ∀ w, IsWeighting p.T w → (HasSmoothEnds (weightedData D p.T ε hε.2.1 w) ∨
      ∃ w₀, HasSmoothEnds (weightedData D q.T ε' hε'.2.1 w₀)) →
      ∃ f, f ∈ stateSet D Z V n p.T ε h ∧ f ∈ stateSet D Z V n q.T ε' h' by
    ext f
    constructor <;> intro hf <;> obtain ⟨_, w₀, hw₀, hd, -⟩ := id hf
    · obtain ⟨w, hw⟩ := exists_isWeighting hε.2.1
      obtain ⟨g, hgp, hgq⟩ := key w hw (Or.inr ⟨w₀, hd⟩)
      rwa [stateSet_subsingleton hfree hf hgq]
    · obtain ⟨g, hgp, hgq⟩ := key w₀ hw₀ (Or.inl hd)
      rwa [stateSet_subsingleton hfree hf hgp]
  intro w hw hd
  let num := Fintype.equivFin (p.T.Simplex 3)
  let numq := Fintype.equivFin (q.T.Simplex 3)
  obtain ⟨T', f', star, other, m, hcov, hne, hcstar, hpstar, hcother, hpother, hm4, hbal, hfstar,
      hfother, -, hvd, hmap⟩ :=
    exists_starTetra (hθ := hθ) Z hr hpillow hball (SurgeryHQFT.isOriented_ofTriangulation hε)
      (fun t => w (num.symm t)) (num sp)
  obtain ⟨σ, hre, hσstar, hσother⟩ := exists_reindex_new hex hadm hv hA hQ
    (T := TetraSystem.ofTriangulation p.T ε hε.2.1)
    (Tq := TetraSystem.ofTriangulation q.T ε' hε'.2.1) (T' := T') num numq
    (fun s y => DFunLike.congr_fun
      (congrArg TriangulationB.Simplex.toSingular (num.symm_apply_apply s)) y)
    (fun s y => DFunLike.congr_fun
      (congrArg TriangulationB.Simplex.toSingular (numq.symm_apply_apply s)) y)
    (fun s => congrArg (fun s => ε s == -1) (num.symm_apply_apply s))
    (fun s => congrArg (fun s => ε' s == -1) (numq.symm_apply_apply s)) hag
    hsp hsq hσp hσq hcov hne hcstar hpstar hcother hpother
  -- the exponents after the move
  have hF : Bijective (Sum.elim star other) := by
    refine ⟨star.injective.sumElim other.injective hne, fun t => ?_⟩
    rcases hcov t with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr s, rfl⟩
  let wT : Fin T'.card → Fin 4 → Fin 4 → ℕ := fun x =>
    Sum.elim (fun i : Fin 4 => m i.castSucc) (fun t => w (num.symm t.1))
      ((Equiv.ofBijective _ hF).symm x)
  have hwT : ∀ x, wT (Sum.elim star other x) =
      Sum.elim (fun i : Fin 4 => m i.castSucc) (fun t => w (num.symm t.1)) x := fun x => by
    simp only [wT, Equiv.ofBijective_symm_apply_apply]
  let w' : q.T.Simplex 3 → Fin 4 → Fin 4 → ℕ := fun s => wT (σ.symm (numq s))
  have hw'σ : ∀ x, w' (numq.symm (σ x)) = wT x := fun x =>
    congrArg wT ((congrArg σ.symm (numq.apply_symm_apply _)).trans (σ.symm_apply_apply x))
  have hw' : IsWeighting q.T w' := by
    refine isWeighting_exchange (c := 1) (c' := 4) (P := {4}) (miss := four)
      (miss' := Fin.castSuccEmb) (m := m) (sp := fun _ => sp) (sq := sq)
      (far := fun t : {t : Fin (TetraSystem.ofTriangulation p.T ε hε.2.1).card // t ≠ num sp}
        => num.symm t.1)
      (far' := fun t => numq.symm (σ (other t))) hex hadm hbd hv (by simp [hQ]) hbal ?_ ?_
      (fun _ => hsp.trans (congrArg (v ∘ ·) Fin.succAbove_last).symm) hsq (fun t => (hσother t).2.2)
      (fun t => (hσother t).1) ?_ ?_ hw
      (fun _ => (congrArg w (num.symm_apply_apply sp)).symm.trans hm4.symm) (fun i => ?_)
      fun t => ?_
    · exact (range_unique (f := four)).trans (Finset.coe_singleton _).symm
    · ext i
      rw [Set.mem_compl_iff, Finset.coe_singleton, Set.mem_singleton_iff]
      exact Fin.exists_castSucc_eq
    · refine ⟨Function.Injective.sumElim (fun t t' _ => Subsingleton.elim t t')
        (fun t t' e => Subtype.ext (num.symm.injective e)) fun _ t e =>
          t.2 (num.symm_apply_eq.1 e.symm), fun s => ?_⟩
      by_cases hs : s = sp
      · exact ⟨Sum.inl 0, hs.symm⟩
      · exact ⟨Sum.inr ⟨num s, fun e => hs (num.injective e)⟩, num.symm_apply_apply s⟩
    · have : Sum.elim sq (fun t => numq.symm (σ (other t))) =
          numq.symm ∘ σ ∘ Sum.elim star other := funext fun x => by
        rcases x with i | t
        exacts [(hσstar i).symm, rfl]
      rw [this]
      exact numq.symm.bijective.comp (σ.bijective.comp hF)
    · exact (congrArg w' (hσstar i)).symm.trans ((hw'σ _).trans (hwT (Sum.inl i)))
    · exact (hw'σ _).trans (hwT (Sum.inr t))
  have hcoupon : ∀ x, datumCoupon D ((TetraSystem.ofTriangulation q.T ε' hε'.2.1).positive (σ x))
      (w' (numq.symm (σ x))) = f' x := fun x => by
    obtain ⟨x, rfl⟩ := hF.2 x
    refine (congrArg₂ (datumCoupon D) (hre _).2 ((hw'σ _).trans (hwT x))).trans ?_
    rcases x with i | t
    · exact (hfstar i).symm
    · rw [Sum.elim_inr, Sum.elim_inr, hpother]
      exact (hfother t).symm
  have hdp : HasSmoothEnds (weightedData D p.T ε hε.2.1 w) := by
    rcases hd with hd | ⟨w₀, hd⟩
    · exact hd
    · exact hvd.1 ((hasSmoothEnds_iff_of_reindex (f := f') hre).1 hd)
  obtain ⟨a, ha, hKa⟩ := hmap hdp n
  refine ⟨vertexFactor D p.T • a, ⟨hε, w, hw, hdp, a, ha, rfl⟩,
    ⟨hε', w', hw', (hasSmoothEnds_iff_of_reindex (f := f') hre).2 (hvd.2 hdp), _,
      (isGraphMap_iff_of_reindex (f := f') hre hcoupon Z _).2 hKa, ?_⟩⟩
  rw [vertexFactor_new D hex hA2 hQ hbd hnew, Units.smul_def, smul_smul,
    mul_comm (((D.phi ^ 2 : kˣ) : k)), mul_assoc, Units.mul_inv, mul_one]

end FieldTheoryResults.Orbifold

end
