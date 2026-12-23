import Canon.AlgebraicTopology.Operad.Basic

/-!
# The little cubes operad of rectilinear embeddings

The open cube `□^k` is `(-1, 1)^k` in `ℝ^k`.  A rectilinear embedding of `□^k` in itself is a map
`x ↦ (a₁ x₁ + b₁, …, a_k x_k + b_k)` with all `aᵢ > 0` that sends the cube into itself, and a
rectilinear embedding of `□^k × S` in `□^k` is a family of such maps, one for each `s` in `S`,
whose images are pairwise disjoint.  The rectilinear embeddings of `□^k × {1, …, n}` in `□^k`,
as `n` varies, are the operations of the little `k`-cubes operad: they are composed as maps, the
identity map of the cube is the unit, and the symmetric groups permute the cubes.

An embedding is recorded by its coefficients, the family of the pairs `(a, b)`, and the space of
the embeddings carries the topology of the coefficients.

## Main definitions

* `Operad.openCube k`: the open cube `(-1, 1)^k`.
* `Operad.rectilinearMap c`: the map `x ↦ a x + b` with coefficients `c = (a, b)`.
* `Operad.IsRectEmbedding c`: the family `c` of coefficients is a rectilinear embedding.
* `Operad.rectilinearLittleCubes k`: the little `k`-cubes operad.
-/

namespace Operad

/-- The open cube `□^k = (-1, 1)^k` in `ℝ^k`. -/
def openCube (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ => Set.Ioo (-1) 1

/-- The map `x ↦ (a₁ x₁ + b₁, …, a_k x_k + b_k)` of `ℝ^k` with the coefficients `c = (a, b)`. -/
def rectilinearMap {k : ℕ} (c : (Fin k → ℝ) × (Fin k → ℝ)) (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i => c.1 i * x i + c.2 i

/-- The coefficients of the composite of two maps `x ↦ a x + b`: the map with the coefficients
`rectilinearComp c d` is the map with the coefficients `d` followed by the map with the
coefficients `c`. -/
def rectilinearComp {k : ℕ} (c d : (Fin k → ℝ) × (Fin k → ℝ)) : (Fin k → ℝ) × (Fin k → ℝ) :=
  (fun i => c.1 i * d.1 i, fun i => c.1 i * d.2 i + c.2 i)

/-- The map with the coefficients `rectilinearComp c d` is the composite of the map with the
coefficients `d` followed by the map with the coefficients `c`. -/
theorem rectilinearMap_rectilinearComp {k : ℕ} (c d : (Fin k → ℝ) × (Fin k → ℝ)) :
    rectilinearMap (rectilinearComp c d) = rectilinearMap c ∘ rectilinearMap d := by
  funext x i
  simp only [rectilinearMap, rectilinearComp, Function.comp_apply]
  ring

/-- The family `c` of coefficients, indexed by `S`, is a *rectilinear embedding* of `□^k × S` in
`□^k`: for every `s` the map `x ↦ a x + b` with the coefficients `c s = (a, b)` has all `aᵢ`
positive and sends the open cube into itself, and the images of the open cube under the maps of
distinct indices are disjoint. -/
def IsRectEmbedding {k : ℕ} {S : Type*} (c : S → (Fin k → ℝ) × (Fin k → ℝ)) : Prop :=
  (∀ s i, 0 < (c s).1 i) ∧ (∀ s, Set.MapsTo (rectilinearMap (c s)) (openCube k) (openCube k)) ∧
    Pairwise fun s t =>
      Disjoint (rectilinearMap (c s) '' openCube k) (rectilinearMap (c t) '' openCube k)

namespace IsRectEmbedding

variable {k : ℕ}

/-- The maps of a rectilinear embedding are injective. -/
theorem injective_rectilinearMap {S : Type*} {c : S → (Fin k → ℝ) × (Fin k → ℝ)}
    (hc : IsRectEmbedding c) (s : S) : Function.Injective (rectilinearMap (c s)) := by
  intro x y h
  funext i
  have hi := congrFun h i
  simp only [rectilinearMap, add_left_inj] at hi
  exact mul_left_cancel₀ (ne_of_gt (hc.1 s i)) hi

/-- The empty family is a rectilinear embedding. -/
theorem of_isEmpty {S : Type*} [IsEmpty S] (c : S → (Fin k → ℝ) × (Fin k → ℝ)) :
    IsRectEmbedding c :=
  ⟨fun s => isEmptyElim s, fun s => isEmptyElim s, fun s => isEmptyElim s⟩

/-- The identity map of the cube, with the coefficients `(1, 0)`, is a rectilinear embedding of
one cube. -/
theorem one : IsRectEmbedding fun _ : Fin 1 => ((1 : Fin k → ℝ), (0 : Fin k → ℝ)) := by
  refine ⟨fun _ _ => by simp, fun _ x hx => ?_, fun s t h => (h (Subsingleton.elim s t)).elim⟩
  have : rectilinearMap ((1 : Fin k → ℝ), (0 : Fin k → ℝ)) x = x := by
    funext i
    simp [rectilinearMap]
  rwa [this]

/-- A subfamily of a rectilinear embedding, without repetitions, is a rectilinear embedding. -/
theorem comp_injective {S T : Type*} {c : S → (Fin k → ℝ) × (Fin k → ℝ)}
    (hc : IsRectEmbedding c) {f : T → S} (hf : Function.Injective f) : IsRectEmbedding (c ∘ f) :=
  ⟨fun t i => hc.1 (f t) i, fun t => hc.2.1 (f t), hc.2.2.comp_of_injective hf⟩

/-- Rectilinear embeddings `d s` put into the cubes of a rectilinear embedding `c`, each map of
`d s` followed by the map of `c` with the index `s`, form a rectilinear embedding. -/
theorem sigma {S : Type*} {T : S → Type*} {c : S → (Fin k → ℝ) × (Fin k → ℝ)}
    {d : ∀ s, T s → (Fin k → ℝ) × (Fin k → ℝ)} (hc : IsRectEmbedding c)
    (hd : ∀ s, IsRectEmbedding (d s)) :
    IsRectEmbedding fun p : Σ s, T s => rectilinearComp (c p.1) (d p.1 p.2) := by
  refine ⟨fun p i => ?_, fun p => ?_, ?_⟩
  · have h1 := hc.1 p.1 i
    have h2 := (hd p.1).1 p.2 i
    simp only [rectilinearComp]
    positivity
  · rw [rectilinearMap_rectilinearComp]
    exact (hc.2.1 p.1).comp ((hd p.1).2.1 p.2)
  · rintro ⟨s, t⟩ ⟨s', t'⟩ h
    simp only [rectilinearMap_rectilinearComp, Set.image_comp]
    by_cases hs : s = s'
    · subst hs
      exact (Set.disjoint_image_iff (hc.injective_rectilinearMap s)).2
        ((hd s).2.2 fun e => h (Sigma.ext rfl (heq_of_eq e)))
    · exact (hc.2.2 hs).mono (Set.image_mono ((hd s).2.1 t).image_subset)
        (Set.image_mono ((hd s').2.1 t').image_subset)

end IsRectEmbedding

/-- The *little `k`-cubes operad*.  Its space of `n`-ary operations is the space of the
rectilinear embeddings of `□^k × {1, …, n}` in `□^k`, where `□^k = (-1, 1)^k` is the open cube:
the families, indexed by `{1, …, n}`, of maps `x ↦ (a₁ x₁ + b₁, …, a_k x_k + b_k)` with all
`aᵢ > 0` that send the open cube into itself and have pairwise disjoint images of the open cube.
An embedding is recorded by the family of its coefficients `(a, b)`, and the space of the
embeddings is a subspace of the space `(ℝ^k × ℝ^k)^n` of the coefficients.  The unit is the
identity map of the cube.  The composite of an embedding `c` of `n` cubes with embeddings `d₁`,
…, `dₙ` puts the cubes of `dᵢ` into the `i`-th cube of `c`: its maps are the composites of a map
of `dᵢ` followed by the `i`-th map of `c`.  A bijection of the indices permutes the cubes.

See more: lurie-ha p.758
Convention: an embedding is recorded by the family of its coefficients (a, b), which determines it and is determined by it; the cubes are indexed by Fin n, and a bijection e of the indices moves the cube with the index s to the index e s. -/
def rectilinearLittleCubes (k : ℕ) : Operad.{0} where
  ops n := {c : Fin n → (Fin k → ℝ) × (Fin k → ℝ) // IsRectEmbedding c}
  top _ := instTopologicalSpaceSubtype
  uniqueZero :=
    { default := ⟨Fin.elim0, IsRectEmbedding.of_isEmpty _⟩
      uniq := fun _ => Subtype.ext (funext fun r => r.elim0) }
  one := ⟨fun _ => (1, 0), IsRectEmbedding.one⟩
  relabel e c := ⟨c.1 ∘ e.symm, c.2.comp_injective e.symm.injective⟩
  comp js c d :=
    ⟨(fun p : Σ i, Fin (js i) => rectilinearComp (c.1 p.1) ((d p.1).1 p.2)) ∘ finSigmaFinEquiv.symm,
      (c.2.sigma fun i => (d i).2).comp_injective finSigmaFinEquiv.symm.injective⟩
  continuous_relabel e :=
    ((continuous_pi fun r => continuous_apply (e.symm r)).comp continuous_subtype_val).subtype_mk _
  continuous_comp js := by
    have hcomp : Continuous fun p : ((Fin k → ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)) =>
        rectilinearComp p.1 p.2 := by
      unfold rectilinearComp
      fun_prop
    refine (continuous_pi fun m => hcomp.comp (.prodMk ?_ ?_)).subtype_mk _
    · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_apply _).comp (continuous_subtype_val.comp
        ((continuous_apply _).comp continuous_snd))
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp c := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.eq_comp_symm]
    funext l
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.uniqueSigma_symm_apply,
      Equiv.symm_apply_apply]
    ext i <;> simp [rectilinearComp]
  comp_one c := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.eq_comp_symm]
    funext i
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaUnique_symm_apply,
      Equiv.symm_apply_apply]
    ext j <;> simp [rectilinearComp]
  comp_assoc js ls c d e := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.eq_comp_symm]
    funext x
    obtain ⟨⟨i, y⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain ⟨⟨l, r⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply, Equiv.sigmaAssoc, Equiv.coe_fn_symm_mk]
    repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrRight_apply] |
      rw [Equiv.sigmaCongrLeft_apply])
    ext j <;> simp only [rectilinearComp] <;> ring
  comp_relabel_left e js c d := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.eq_comp_symm]
    funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrLeft_apply])
  comp_relabel_right js js' τ c d := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.eq_comp_symm]
    funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    have key : ∀ (Y : Σ i, Fin (js' i)) (X : Σ i, Fin (js i)) i' l', Y = ⟨i', τ i' l'⟩ →
        X = ⟨i', l'⟩ → rectilinearComp (c.1 Y.1) ((d Y.1).1 ((τ Y.1).symm Y.2)) =
          rectilinearComp (c.1 X.1) ((d X.1).1 X.2) := by
      rintro _ _ i' l' rfl rfl
      simp only [Equiv.symm_apply_apply]
    simp only [Function.comp_apply, Equiv.trans_apply]
    exact key _ _ i l (by simp only [Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply])
      (by simp only [Equiv.symm_apply_apply])

end Operad
