import Canon.Lemmas.Topology.CubeLifts

universe u

open Topology unitInterval

namespace DeltaGeneratedQuillen

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {p : C(A, B)}

/-- A map of a product of two cubes lifts, with a given lift over the boundary of the product. -/
theorem HasCubeLifts.exists_lift_prod (hp : HasCubeLifts p) (m n : ℕ)
    (α : C(Cube.boundary (Fin m) × I^(Fin n), A)) (β : C((I^(Fin m)) × Cube.boundary (Fin n), A))
    (h : ∀ s t, α (s, t.1) = β (s.1, t)) (H : C((I^(Fin m)) × I^(Fin n), B))
    (hα : ∀ s t, H (s.1, t) = p (α (s, t))) (hβ : ∀ s t, H (s, t.1) = p (β (s, t))) :
    ∃ G : C((I^(Fin m)) × I^(Fin n), A), (∀ s t, G (s.1, t) = α (s, t)) ∧
      (∀ s t, G (s, t.1) = β (s, t)) ∧ p.comp G = H := by
  let fst : C(I^(Fin (m + n)), I^(Fin m)) := ⟨fun t i => t (Fin.castAdd n i), by fun_prop⟩
  let snd : C(I^(Fin (m + n)), I^(Fin n)) := ⟨fun t i => t (Fin.natAdd m i), by fun_prop⟩
  let app : C((I^(Fin m)) × I^(Fin n), I^(Fin (m + n))) := ⟨fun q => Fin.append q.1 q.2, by
    refine continuous_pi fun i => ?_
    induction i using Fin.addCases with
    | left i => simp_rw [Fin.append_left]; fun_prop
    | right i => simp_rw [Fin.append_right]; fun_prop⟩
  have hfst : ∀ q, fst (app q) = q.1 := fun q => funext fun i => Fin.append_left _ _ i
  have hsnd : ∀ q, snd (app q) = q.2 := fun q => funext fun i => Fin.append_right _ _ i
  let S : Set (Cube.boundary (Fin (m + n))) := {b | fst b.1 ∈ Cube.boundary (Fin m)}
  let T : Set (Cube.boundary (Fin (m + n))) := {b | snd b.1 ∈ Cube.boundary (Fin n)}
  have hS : IsClosed S :=
    (isClosed_boundary m).preimage (fst.continuous.comp continuous_subtype_val)
  have hT : IsClosed T :=
    (isClosed_boundary n).preimage (snd.continuous.comp continuous_subtype_val)
  have hST : ∀ b : Cube.boundary (Fin (m + n)), b ∈ S ∨ b ∈ T := by
    rintro ⟨b, i, hi⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, hi⟩
    | right i => exact Or.inr ⟨i, hi⟩
  obtain ⟨f, hf₁, hf₂⟩ := exists_glue hS hT hST
    (α.comp ⟨fun b => (⟨fst b.1.1, b.2⟩, snd b.1.1), by fun_prop⟩)
    (β.comp ⟨fun b => (fst b.1.1, ⟨snd b.1.1, b.2⟩), by fun_prop⟩)
    fun b hb hb' => h ⟨fst b.1, hb⟩ ⟨snd b.1, hb'⟩
  obtain ⟨L, hL, hpL⟩ := hp (m + n) f (H.comp ⟨fun t => (fst t, snd t), by fun_prop⟩) fun b => by
    rcases hST b with hb | hb
    · rw [hf₁ ⟨b, hb⟩]
      exact hα ⟨fst b.1, hb⟩ (snd b.1)
    · rw [hf₂ ⟨b, hb⟩]
      exact hβ (fst b.1) ⟨snd b.1, hb⟩
  refine ⟨L.comp app, fun s t => ?_, fun s t => ?_, ContinuousMap.ext fun q => ?_⟩
  · have hs : fst (app (s.1, t)) ∈ Cube.boundary (Fin m) := by rw [hfst]; exact s.2
    have hb : app (s.1, t) ∈ Cube.boundary (Fin (m + n)) := hs.imp' (Fin.castAdd n) fun _ => id
    refine (hL ⟨_, hb⟩).trans ((hf₁ ⟨⟨_, hb⟩, hs⟩).trans (congrArg α (Prod.ext ?_ ?_)))
    · exact Subtype.ext (hfst _)
    · exact hsnd _
  · have ht : snd (app (s, t.1)) ∈ Cube.boundary (Fin n) := by rw [hsnd]; exact t.2
    have hb : app (s, t.1) ∈ Cube.boundary (Fin (m + n)) := ht.imp' (Fin.natAdd m) fun _ => id
    refine (hL ⟨_, hb⟩).trans ((hf₂ ⟨⟨_, hb⟩, ht⟩).trans (congrArg β (Prod.ext ?_ ?_)))
    · exact hfst _
    · exact Subtype.ext (hsnd _)
  · exact (DFunLike.congr_fun hpL (app q)).trans (congrArg H (Prod.ext (hfst q) (hsnd q)))

end DeltaGeneratedQuillen
