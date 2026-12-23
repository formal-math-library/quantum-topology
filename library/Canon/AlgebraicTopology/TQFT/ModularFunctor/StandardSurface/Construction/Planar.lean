import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base
import Mathlib.Tactic.Linarith

/-!
# The standard triangulations have no crossing cycles

A flux on the edges of `Kn n` that vanishes along the boundary circles and has no source in any
triangle is a coboundary, so cycles on the realisation cross zero times: the standard surfaces are
planar. Disjoint unions inherit the property.

## Main results

* `StandardSurfaceConstruction.crossFree_Kn`: the property for `Kn n`.
* `StandardSurfaceConstruction.Tri.CrossFree.sum`: it passes to disjoint unions.
-/

noncomputable section

namespace StandardSurfaceConstruction

theorem Tri.CrossFree.sum {V ι V' ι' : Type} {K : Tri V ι} {K' : Tri V' ι'} (h : K.CrossFree)
    (h' : K'.CrossFree) : (K.sum K').CrossFree := by
  intro α ha ht hb
  have hpos : ∀ p q r, K.pos ![p, q, r] → (K.sum K').pos ![Sum.inl p, Sum.inl q, Sum.inl r] :=
    fun p q r hp => Or.inl ⟨_, hp, by funext k; fin_cases k <;> rfl⟩
  have hpos' : ∀ p q r, K'.pos ![p, q, r] →
      (K.sum K').pos ![Sum.inr p, Sum.inr q, Sum.inr r] :=
    fun p q r hp => Or.inr ⟨_, hp, by funext k; fin_cases k <;> rfl⟩
  obtain ⟨φ, hφ⟩ := h (fun p q => α (Sum.inl p) (Sum.inl q)) (fun _ _ => ha _ _)
    (fun p q r hp => ht _ _ _ (hpos p q r hp)) (fun i m => hb (Sum.inl i) m)
  obtain ⟨φ', hφ'⟩ := h' (fun p q => α (Sum.inr p) (Sum.inr q)) (fun _ _ => ha _ _)
    (fun p q r hp => ht _ _ _ (hpos' p q r hp)) (fun i m => hb (Sum.inr i) m)
  refine ⟨Sum.elim φ φ', fun a p q hp => ?_⟩
  rcases hp with ⟨g, hg, e⟩ | ⟨g, hg, e⟩
  all_goals
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    simp only [Matrix.cons_val, Function.comp_apply] at e1 e2
    subst e1 e2
    have hg' : g = ![g 0, g 1, g 2] := by funext k; fin_cases k <;> rfl
    rw [hg'] at hg
  · exact hφ _ _ _ hg
  · exact hφ' _ _ _ hg

/-- The flux condition holds on the standard triangulation of the sphere with `n` holes. -/
theorem crossFree_Kn (n : ℕ) : (Kn n).CrossFree := by
  intro α ha ht hb
  have tri : ∀ {u v w : Vx n}, Gen n u v w → α u v + α v w + α w u = 0 :=
    fun h => ht _ _ _ (Or.inl h)
  -- the inner loop of each collar carries as little flux as the boundary circle outside it
  have loop : ∀ j : Fin n, α (vI j 0) (vI j 1) + α (vI j 1) (vI j 2) + α (vI j 2) (vI j 3) +
      α (vI j 3) (vI j 0) = 0 := fun j => by
    have b0 : α (vB j 0) (vB j 1) = 0 := hb j 0
    have b1 : α (vB j 1) (vB j 2) = 0 := hb j 1
    have b2 : α (vB j 2) (vB j 3) = 0 := hb j 2
    have b3 : α (vB j 3) (vB j 0) = 0 := hb j 3
    have c10 : α (vB j 0) (vB j 1) + α (vB j 1) (vI j 1) + α (vI j 1) (vB j 0) = 0 :=
      tri (.c1 j 0 (by decide))
    have c11 : α (vB j 1) (vB j 2) + α (vB j 2) (vI j 2) + α (vI j 2) (vB j 1) = 0 :=
      tri (.c1 j 1 (by decide))
    have c20 : α (vB j 0) (vI j 1) + α (vI j 1) (vI j 0) + α (vI j 0) (vB j 0) = 0 :=
      tri (.c2 j 0 (by decide))
    have c21 : α (vB j 1) (vI j 2) + α (vI j 2) (vI j 1) + α (vI j 1) (vB j 1) = 0 :=
      tri (.c2 j 1 (by decide))
    have c32 : α (vB j 2) (vB j 3) + α (vB j 3) (vI j 2) + α (vI j 2) (vB j 2) = 0 :=
      tri (.c3 j 2 (by decide))
    have c33 : α (vB j 3) (vB j 0) + α (vB j 0) (vI j 3) + α (vI j 3) (vB j 3) = 0 :=
      tri (.c3 j 3 (by decide))
    have c42 : α (vB j 3) (vI j 3) + α (vI j 3) (vI j 2) + α (vI j 2) (vB j 3) = 0 :=
      tri (.c4 j 2 (by decide))
    have c43 : α (vB j 0) (vI j 0) + α (vI j 0) (vI j 3) + α (vI j 3) (vB j 0) = 0 :=
      tri (.c4 j 3 (by decide))
    linarith [ha (vI j 0) (vI j 1), ha (vI j 1) (vI j 2), ha (vI j 2) (vI j 3),
      ha (vI j 3) (vI j 0), ha (vB j 1) (vI j 1), ha (vI j 1) (vB j 0), ha (vB j 2) (vI j 2),
      ha (vI j 2) (vB j 1), ha (vI j 0) (vB j 0), ha (vB j 3) (vI j 2), ha (vB j 0) (vI j 3),
      ha (vI j 3) (vB j 3)]
  -- the potential of the second hub, read off at the first port of each hole, does not depend
  -- on the hole
  let κ : Fin n → ℝ := fun j => α vF (vI j 1) - α vK (vI j 1)
  have hk3 : ∀ j : Fin n, α vF (vI j 3) - α vK (vI j 3) = κ j := fun j => by
    linarith [loop j, tri (Gen.k1 j), tri (Gen.k2 j), tri (Gen.f1 j), tri (Gen.f2 j),
      ha vF (vI j 3), ha vK (vI j 3), ha vF (vI j 1), ha vK (vI j 1), ha vK (vI j 2),
      ha vF (vI j 0), ha (vI j 0) (vI j 1), ha (vI j 1) (vI j 2), ha (vI j 2) (vI j 3),
      ha (vI j 3) (vI j 0)]
  have hks : ∀ j : Fin n, α vF (vS j) - α vK (vS j) = κ j := fun j => by
    linarith [tri (Gen.s1 j), tri (Gen.s2 j), ha vF (vS j), ha vK (vS j), ha vF (vI j 1),
      ha vK (vI j 1), ha (vI j 1) (vS j)]
  have hnext : ∀ j : Fin n, κ (finRotate n j) = κ j := fun j => by
    linarith [hks j, hk3 (finRotate n j), tri (Gen.s3 j), tri (Gen.s4 j), ha vF (vS j),
      ha vK (vS j), ha vF (vI (finRotate n j) 3), ha vK (vI (finRotate n j) 3),
      ha (vI (finRotate n j) 3) (vS j)]
  obtain ⟨c, hc⟩ : ∃ c, ∀ j, κ j = c := by
    cases n with
    | zero => exact ⟨0, fun j => j.elim0⟩
    | succ m =>
      refine ⟨κ 0, fun j => ?_⟩
      induction j using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have : finRotate (m + 1) i.castSucc = i.succ := by
          rw [finRotate_apply]
          exact Fin.coeSucc_eq_succ
        rw [← this, hnext, ih]
  refine ⟨Sum.elim (fun jm => α vF (vI jm.1 0) + α (vI jm.1 0) (vB jm.1 0))
    (Sum.elim (fun jm => if jm.2 = 2 then c + α vK (vI jm.1 2) else α vF (vI jm.1 jm.2))
      (Sum.elim (fun j => α vF (vS j)) fun b => if b then 0 else c)), fun a p q hp => ?_⟩
  have key : ∀ u v w, Gen n u v w →
      let φ : Vx n → ℝ := Sum.elim (fun jm => α vF (vI jm.1 0) + α (vI jm.1 0) (vB jm.1 0))
        (Sum.elim (fun jm => if jm.2 = 2 then c + α vK (vI jm.1 2) else α vF (vI jm.1 jm.2))
          (Sum.elim (fun j => α vF (vS j)) fun b => if b then 0 else c))
      α u v = φ v - φ u ∧ α v w = φ w - φ v ∧ α w u = φ u - φ w := by
    intro u v w hg φ
    have h0 := tri hg
    suffices α u v = φ v - φ u ∧ α v w = φ w - φ v from
      ⟨this.1, this.2, by linarith [this.1, this.2]⟩
    have hB : ∀ j m, φ (vB j m) = α vF (vI j 0) + α (vI j 0) (vB j 0) := fun _ _ => rfl
    have hI : ∀ j, φ (vI j 0) = α vF (vI j 0) ∧ φ (vI j 1) = α vF (vI j 1) ∧
        φ (vI j 2) = c + α vK (vI j 2) ∧ φ (vI j 3) = α vF (vI j 3) := fun j =>
      ⟨rfl, rfl, rfl, rfl⟩
    have hS : ∀ j, φ (vS j) = α vF (vS j) := fun _ => rfl
    have hF : φ vF = 0 := rfl
    have hK : φ vK = c := rfl
    have eF : ∀ j, α (vI j 3) (vI j 0) = φ (vI j 0) - φ (vI j 3) ∧
        α (vI j 0) (vI j 1) = φ (vI j 1) - φ (vI j 0) := fun j => by
      obtain ⟨e0, e1, -, e3⟩ := hI j
      constructor <;> linarith [tri (Gen.f1 j), tri (Gen.f2 j), ha vF (vI j 3), ha vF (vI j 0),
        ha vF (vI j 1)]
    have eK : ∀ j, α vK (vI j 1) = φ (vI j 1) - c ∧ α vK (vI j 2) = φ (vI j 2) - c ∧
        α vK (vI j 3) = φ (vI j 3) - c ∧ α vK (vS j) = φ (vS j) - c := fun j => by
      obtain ⟨-, e1, e2, e3⟩ := hI j
      have h1 : α vF (vI j 1) - α vK (vI j 1) = c := hc j
      have h3 : α vF (vI j 3) - α vK (vI j 3) = c := (hk3 j).trans (hc j)
      have hs : α vF (vS j) - α vK (vS j) = c := (hks j).trans (hc j)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hS j]
    have eR : ∀ j, α (vI j 1) (vI j 2) = φ (vI j 2) - φ (vI j 1) ∧
        α (vI j 2) (vI j 3) = φ (vI j 3) - φ (vI j 2) := fun j => by
      obtain ⟨k1, k2, k3, -⟩ := eK j
      constructor <;> linarith [tri (Gen.k1 j), tri (Gen.k2 j), ha vK (vI j 1), ha vK (vI j 2),
        ha vK (vI j 3)]
    have eB : ∀ j, α (vB j 0) (vB j 1) = 0 ∧ α (vB j 1) (vB j 2) = 0 ∧ α (vB j 2) (vB j 3) = 0 ∧
        α (vB j 3) (vB j 0) = 0 := fun j => ⟨hb j 0, hb j 1, hb j 2, hb j 3⟩
    cases hg with
    | c1 j m hm =>
      obtain ⟨b0, b1, -, -⟩ := eB j
      obtain ⟨e0, e1, e2, -⟩ := hI j
      obtain ⟨-, f2⟩ := eF j
      obtain ⟨r1, -⟩ := eR j
      have q0 := tri (Gen.c1 j (0 : Fin 4) (by decide))
      have q0' := tri (Gen.c2 j (0 : Fin 4) (by decide))
      have q1 := tri (Gen.c1 j (1 : Fin 4) (by decide))
      have q1' := tri (Gen.c2 j (1 : Fin 4) (by decide))
      simp only [Fin.isValue, show (0 : Fin 4) + 1 = 1 from rfl,
        show (1 : Fin 4) + 1 = 2 from rfl] at q0 q0' q1 q1'
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, show (0 : Fin 4) + 1 = 1 from rfl,
            show (1 : Fin 4) + 1 = 2 from rfl] at h0 ⊢
           constructor <;> linarith [hB j 0, hB j 1, hB j 2, ha (vI j 0) (vB j 0),
             ha (vI j 0) (vI j 1), ha (vI j 1) (vI j 2), ha (vI j 1) (vB j 0),
             ha (vB j 1) (vI j 1), ha (vI j 2) (vB j 1), ha (vB j 2) (vI j 2)])
    | c2 j m hm =>
      obtain ⟨b0, b1, -, -⟩ := eB j
      obtain ⟨e0, e1, e2, -⟩ := hI j
      obtain ⟨-, f2⟩ := eF j
      obtain ⟨r1, -⟩ := eR j
      have q0 := tri (Gen.c1 j (0 : Fin 4) (by decide))
      have q0' := tri (Gen.c2 j (0 : Fin 4) (by decide))
      have q1' := tri (Gen.c2 j (1 : Fin 4) (by decide))
      simp only [Fin.isValue, show (0 : Fin 4) + 1 = 1 from rfl,
        show (1 : Fin 4) + 1 = 2 from rfl] at q0 q0' q1'
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, show (0 : Fin 4) + 1 = 1 from rfl,
            show (1 : Fin 4) + 1 = 2 from rfl] at h0 ⊢
           constructor <;> linarith [hB j 0, hB j 1, ha (vI j 0) (vB j 0),
             ha (vI j 0) (vI j 1), ha (vI j 1) (vI j 2), ha (vI j 1) (vB j 0),
             ha (vB j 1) (vI j 1), ha (vI j 2) (vB j 1)])
    | c3 j m hm =>
      obtain ⟨-, -, b2, b3⟩ := eB j
      obtain ⟨e0, -, e2, e3⟩ := hI j
      obtain ⟨f1, -⟩ := eF j
      obtain ⟨-, r2⟩ := eR j
      have q3 := tri (Gen.c3 j (3 : Fin 4) (by decide))
      have q3' := tri (Gen.c4 j (3 : Fin 4) (by decide))
      have q2' := tri (Gen.c4 j (2 : Fin 4) (by decide))
      simp only [Fin.isValue, show (2 : Fin 4) + 1 = 3 from rfl,
        show (3 : Fin 4) + 1 = 0 from rfl] at q3 q3' q2'
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | (simp only [Fin.reduceFinMk, Fin.isValue, show (2 : Fin 4) + 1 = 3 from rfl,
            show (3 : Fin 4) + 1 = 0 from rfl] at h0 ⊢
           constructor <;> linarith [hB j 0, hB j 2, hB j 3, ha (vI j 0) (vB j 0),
             ha (vI j 3) (vI j 0), ha (vI j 2) (vI j 3), ha (vI j 3) (vB j 0),
             ha (vB j 3) (vI j 3), ha (vI j 2) (vB j 3)])
    | c4 j m hm =>
      obtain ⟨-, -, b2, b3⟩ := eB j
      obtain ⟨e0, -, e2, e3⟩ := hI j
      obtain ⟨f1, -⟩ := eF j
      obtain ⟨-, r2⟩ := eR j
      have q3 := tri (Gen.c3 j (3 : Fin 4) (by decide))
      have q3' := tri (Gen.c4 j (3 : Fin 4) (by decide))
      simp only [Fin.isValue, show (3 : Fin 4) + 1 = 0 from rfl] at q3 q3'
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | (simp only [Fin.reduceFinMk, Fin.isValue, show (2 : Fin 4) + 1 = 3 from rfl,
            show (3 : Fin 4) + 1 = 0 from rfl] at h0 ⊢
           constructor <;> linarith [hB j 0, hB j 3, ha (vI j 0) (vB j 0),
             ha (vI j 3) (vI j 0), ha (vI j 2) (vI j 3), ha (vI j 3) (vB j 0),
             ha (vB j 3) (vI j 3)])
    | f1 j =>
      obtain ⟨e0, -, -, e3⟩ := hI j
      constructor <;> linarith [(eF j).1, ha vF (vI j 0)]
    | f2 j =>
      obtain ⟨e0, e1, -, -⟩ := hI j
      constructor <;> linarith [(eF j).2, ha vF (vI j 1)]
    | k1 j =>
      constructor <;> linarith [(eR j).1, (eK j).2.1, ha vK (vI j 2)]
    | k2 j =>
      constructor <;> linarith [(eR j).2, (eK j).2.2.1, ha vK (vI j 3)]
    | s1 j =>
      constructor <;> linarith [(eK j).1, (eK j).2.2.2, ha vK (vI j 1)]
    | s2 j =>
      obtain ⟨-, e1, -, -⟩ := hI j
      constructor <;> linarith [hS j, ha vF (vS j), ha vF (vI j 1)]
    | s3 j =>
      obtain ⟨-, -, -, e3⟩ := hI (finRotate n j)
      constructor <;> linarith [hS j, ha vF (vI (finRotate n j) 3)]
    | s4 j =>
      constructor <;> linarith [(eK (finRotate n j)).2.2.1, (eK j).2.2.2,
        ha vK (vI (finRotate n j) 3), ha vK (vS j)]
  rcases hp with h | h | h
  · exact (key _ _ _ h).2.1
  · exact (key _ _ _ h).1
  · exact (key _ _ _ h).2.2

end StandardSurfaceConstruction

end
