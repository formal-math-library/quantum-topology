import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian

/-!
# Two cubes folded into one cube are not their tensor product

A coCartesian edge over the fold out of two unions of cubes leads to their disjoint union up to
homotopy equivalence.  The component in which a cube lands is constant along paths of
rectilinear embeddings, so two cubes folded into one cube give no coCartesian edge.

## Main results

* `FactorizationHomology.RectFam.not_isCoCartesianEdge_fold`.
* `FactorizationHomology.RectFam.not_isCoCartesianEdge_emptyUnion`.
-/

universe w

open CategoryTheory SSet Simplicial Opposite Topology InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace RectFam

/-- The cube of the only member in which a rectilinear morphism puts the cube `c`, if it keeps
it. -/
def landing {k l : ℕ} (h : cubes.{w} (n := n) (fun _ : Fin 1 => k) ⟶ cubes fun _ : Fin 1 => l)
    (c : Fin k) : Option (Fin l) :=
  Sum.elim (fun _ => none) (fun s => some (s.2.map (c, Cube.const 0 (by norm_num))).1)
    (h.1.1 (0 : Fin 1))

/-- The cube in which a cube lands does not change along a path. -/
theorem landing_eq_of_joined {k l : ℕ}
    {h h' : cubes.{w} (n := n) (fun _ : Fin 1 => k) ⟶ cubes fun _ : Fin 1 => l} (hh : Joined h h')
    (c : Fin k) : landing h c = landing h' c := by
  let _ : TopologicalSpace (Option (Fin l)) := ⊥
  have : DiscreteTopology (Option (Fin l)) := ⟨rfl⟩
  have hs : Continuous (Sum.elim (fun _ : PUnit.{1} => (none : Option (Fin l)))
      fun s : Σ j : Fin 1, Emb1 (Sum.inl k : Piece n) (Sum.inl l) =>
        some (s.2.map (c, Cube.const 0 (by norm_num))).1) :=
    continuous_const.sumElim (continuous_sigma fun _ =>
      (continuous_of_discreteTopology (f := (some : Fin l → Option (Fin l)))).comp
        (continuous_fst.comp ((continuous_eval_const _).comp (Emb1.continuous_map _ _))))
  have hc : Continuous fun g : cubes.{w} (n := n) (fun _ : Fin 1 => k) ⟶ cubes fun _ => l =>
      landing g c :=
    hs.comp (continuous_slot (a := cubes.{w} (n := n) fun _ : Fin 1 => k)
      (b := cubes fun _ : Fin 1 => l) (0 : Fin 1))
  obtain ⟨γ⟩ := hh
  have := ((IsLocallyConstant.iff_continuous _).2 (hc.comp γ.continuous))
    |>.apply_eq_of_preconnectedSpace 0 1
  simpa using this

/-- A coCartesian edge over the map of pointed sets `α` out of a family of unions of cubes
factors through the family of the unions along `α` by a morphism that has a homotopy inverse. -/
theorem exists_homotopyInverse_of_isCoCartesianEdge {m l : ℕ} {k : Fin m → ℕ} {N M : Fin l → ℕ}
    {α : Fin m → Option (Fin l)} (e : ∀ j, (Σ i : {i // α i = some j}, Fin (k i)) ≃ Fin (N j))
    (f : cubes.{w} (n := n) k ⟶ cubes M) (hidx : FrFam.Hom.index f.1 = α)
    (hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌))
    (hf : IsCoCartesianEdge (cubeFamilies.proj.{w} n) ⟨_, hm⟩) :
    ∃ (g : cubes.{w} (n := n) N ⟶ cubes M) (g' : cubes M ⟶ cubes N),
      unionHom e ≫ g = f ∧ Joined (𝟙 (cubes N)) (g ≫ g') := by
  let A := InfinityCat.fullSubcomplex (SimplicialNerve (RectFam.{w} n)) Set.univ
  have : IsIso A.ι := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨Subtype.val_injective, fun x => ⟨⟨x, fun _ => Set.mem_univ _⟩, rfl⟩⟩
  have hpb : IsPullback (A.ι ≫ nerveIso.hom) (A.ι ≫ proj.{w} (n := n))
      (cubeFamilies.proj.{w} n) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.assoc, nerveIso_hom_comp_proj]⟩
  have hT : nerveIso.hom.app _
      ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (⟨_, hm⟩ : (cubeFamilies.{w} n : SSet.{w}) _⦋1⦌) := Subtype.ext (nerveMap_app_edge f)
  have hf' := IsCoCartesianEdge.of_isPullback hpb
    (e := (⟨_, fun _ => Set.mem_univ _⟩ : (A : SSet.{w}) _⦋1⦌)) (hT ▸ hf)
  obtain ⟨g, g', γ₁, -, hfac, h₁, h₁', -, -⟩ :=
    CoherentNerve.exists_homotopyInverse_of_isCoCartesianEdge_fullSubcomplex
      (index.{w} n) isConstantOnEdges_index proj (fun _ _ => rfl) Set.univ (unionHom e)
      (isStrictlyCoCartesian_unionHom e) f (𝟙 _) (𝟙 _) (Category.comp_id _) (Category.comp_id _)
      ((Category.comp_id _).trans ((index_unionHom e).trans hidx.symm))
      (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) hf'
  refine ⟨g, g', hfac, (exists_edge_toSSet_iff_joined (TopCat.of (cubes N ⟶ cubes N)) _ _).1
    ⟨γ₁, ?_, ?_⟩⟩
  · rw [← homEquiv'_eq]
    exact h₁
  · rw [← homEquiv'_eq]
    exact h₁'

/-- No morphism that folds two cubes into one cube gives a coCartesian edge: the tensor product
of two cubes is a union of two cubes. -/
theorem not_isCoCartesianEdge_fold
    (f : cubes.{w} (n := n) (fun _ : Fin 2 => 1) ⟶ cubes fun _ : Fin 1 => 1)
    (hidx : FrFam.Hom.index f.1 = fun _ => some (0 : Fin 1))
    (hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌)) :
    ¬ IsCoCartesianEdge (cubeFamilies.proj.{w} n) ⟨_, hm⟩ := by
  intro hf
  have e : ∀ j : Fin 1,
      (Σ _ : {i : Fin 2 // (some (0 : Fin 1)) = some j}, Fin 1) ≃ Fin 2 := fun j =>
    Fintype.equivFinOfCardEq (by simp [Subsingleton.elim j 0])
  obtain ⟨g, g', -, hj⟩ := exists_homotopyInverse_of_isCoCartesianEdge
    (N := fun _ : Fin 1 => 2) (α := fun _ : Fin 2 => some (0 : Fin 1)) e f hidx hm hf
  have hid : ∀ c : Fin 2, landing (𝟙 (cubes.{w} (n := n) fun _ : Fin 1 => 2)) c = some c :=
    fun c => rfl
  have key : landing (g ≫ g') (0 : Fin 2) = landing (g ≫ g') 1 := by
    change Sum.elim _ _ (FrFam.Slot.comp g'.1.1 (g.1.1 (0 : Fin 1))) =
      Sum.elim _ _ (FrFam.Slot.comp g'.1.1 (g.1.1 (0 : Fin 1)))
    rcases hg : g.1.1 (0 : Fin 1) with u | ⟨j, ε⟩
    · rfl
    rcases hg' : g'.1.1 j with u | ⟨j', ε'⟩
    · rw [FrFam.Slot.comp_inr_inl g'.1.1 j ε hg']
      rfl
    · rw [FrFam.Slot.comp_inr_inr g'.1.1 j ε hg']
      have hr : ε'.IsRect := by
        have h := g'.2 j
        rw [hg'] at h
        exact h
      obtain ⟨c', ρ, hρ⟩ := hr.1.exists_rectMap (0 : Fin 1)
      refine congrArg some ?_
      have hy : ∀ p : Fin 1 × Cube n, (ε'.map p).1 = c' := fun p => by
        obtain ⟨a, y⟩ := p
        obtain rfl : a = 0 := Subsingleton.elim _ _
        exact congrArg Prod.fst (hρ y)
      exact (hy _).trans (hy _).symm
  rw [← landing_eq_of_joined hj, ← landing_eq_of_joined hj, hid, hid] at key
  exact absurd (Option.some_injective _ key) (by decide)

/-- The morphism that keeps the empty union of cubes inside one cube is not coCartesian over
the identity. -/
theorem not_isCoCartesianEdge_emptyUnion
    (f : cubes.{w} (n := n) (fun _ : Fin 1 => 0) ⟶ cubes fun _ : Fin 1 => 1)
    (hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌)) :
    ¬ IsCoCartesianEdge (cubeFamilies.proj.{w} n) ⟨_, hm⟩ := fun hf => by
  obtain ⟨i, -, ⟨ε⟩⟩ := exists_cube_of_isCoCartesianEdge_cubeFamilies f.1 (fun _ => ⟨0, rfl⟩)
    (fun _ => ⟨1, rfl⟩) f.2 hf (0 : Fin 1) ⟨Emb1.id _⟩
  exact (ε.map ((0 : Fin 1), Cube.const 0 (by norm_num))).1.elim0

end RectFam

end FactorizationHomology
