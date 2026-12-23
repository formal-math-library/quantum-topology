/-
The generators of a Spin^c structure on stages and their behaviour at bends.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams
import Canon.Lemmas.FloerAnalysis.SpinClass.BallChangeExists
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.FrameExists

/-!
# The generators of a stage in one `Spin^c` structure

* `FloerAnalysis.MOV.Stage.spinSet`: the generators of the stage whose points, in some numbering,
  have the class `s`.
* `FloerAnalysis.MOV.Stage.exists_perms_of_mk_eq`: a numbering of a generator has one point on each
  lower and on each upper circle.
* `FloerAnalysis.MOV.Stage.map_mem_level`: the surface of a stage is the level between its closed
  sides.
* `FloerAnalysis.MOV.Stage.map_basepoint_notMem`: the basepoint is off the circles.
* `FloerAnalysis.MOV.Stage.continuous_map_comp`: the circles of a stage are continuous in the
  manifold.
* `FloerAnalysis.MOV.Stage.existsUnique_mem_spinSet`: each generator of a stage at a side has
  exactly one class.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.IsGeneratorSpinClass SymmetricProductSpace Canon

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FloerAnalysis.MOV.Stage

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- The generators of the stage whose points, in some numbering, have the class `s`. -/
def spinSet (A : Stage M) (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    Set A.diagram.Generator :=
  {x | ∃ p : Fin A.diagram.d → A.diagram.Surface, SymmetricProductSpace.mk p = x.1 ∧
    IsGeneratorSpinClass (closure A.side) A.sideᶜ (fun i => A.map ∘ A.diagram.lower i)
      (fun i => A.map ∘ A.diagram.upper i) (A.map (A.diagram.w (Fin.cast A.k_eq_one.symm 0)))
      (A.map ∘ p) s}

/-- A numbering of a generator has one point on each lower and on each upper circle. -/
theorem exists_perms_of_mk_eq {x : A.diagram.Generator}
    {p : Fin A.diagram.d → A.diagram.Surface} (hp : SymmetricProductSpace.mk p = x.1) :
    ∃ σ τ : Equiv.Perm (Fin A.diagram.d), (∀ k, p k ∈ range (A.diagram.lower (σ k))) ∧
      ∀ k, p k ∈ range (A.diagram.upper (τ k)) := by
  obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := x.2
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff a p).1 (hax.trans hp.symm)
  obtain ⟨τ, hτ⟩ := (mk_eq_mk_iff b (a ∘ σ)).1 (hbx.trans hp.symm)
  exact ⟨σ, τ, fun k => ha (σ k), fun k => congrFun hτ k ▸ hb (τ k)⟩

/-- The surface of a stage is the level between its closed sides. -/
theorem map_mem_level (A : Stage M) (q : A.diagram.Surface) :
    A.map q ∈ closure A.side ∩ A.sideᶜ := by
  have h := A.placed.range_eq.le (mem_range_self q)
  rwa [A.isOpen_side.frontier_eq] at h

/-- The basepoint is off the circles. -/
theorem map_basepoint_notMem (A : Stage M) (i : Fin A.diagram.d) (m : Fin A.diagram.k) :
    A.map (A.diagram.w m) ∉ range (A.map ∘ A.diagram.lower i) ∧
      A.map (A.diagram.w m) ∉ range (A.map ∘ A.diagram.upper i) := by
  constructor <;> rintro ⟨u, hu⟩ <;> have h := A.placed.isEmbedding.injective hu
  exacts [A.diagram.w_notMem m (Or.inl (mem_iUnion.2 ⟨i, u, h⟩)),
    A.diagram.w_notMem m (Or.inr (mem_iUnion.2 ⟨i, u, h⟩))]

/-- The circles of a stage are continuous in the manifold. -/
theorem continuous_map_comp (A : Stage M) {γ : Circle → A.diagram.Surface}
    (h : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) : Continuous (A.map ∘ γ) :=
  A.placed.isEmbedding.continuous.comp h.contMDiff.continuous

/-- A complex diagram with one basepoint has a compatible field, whatever the indices. -/
private theorem exists_isCompatibleField_cast {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {g k d : ℕ} (hk : k = 1)
    (hd : g + k - 1 = d) {H₁ H₂ : Set M.carrier} {lo up : Fin d → Circle → S}
    {z : Fin k → M.carrier} {emb : S → M.carrier}
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ (fun i => emb ∘ lo (Fin.cast hd i))
      (fun i => emb ∘ up (Fin.cast hd i)) z emb) :
    ∃ w, IsCompatibleField H₁ H₂ (fun i => emb ∘ lo i) (fun i => emb ∘ up i) w := by
  subst hk hd
  exact SpinClass.exists_isCompatibleField_of_isComplexHeegaardDiagram h

/-- **Each generator of a stage at a side has exactly one class.** -/
theorem existsUnique_mem_spinSet [ConnectedSpace M.carrier] (hA : IsSide A.side)
    (x : A.diagram.Generator) : ∃! s, x ∈ A.spinSet s := by
  obtain ⟨w, hw⟩ := exists_isCompatibleField_cast A.k_eq_one A.diagram.genus_add_k_sub_one
    (A.isComplexHeegaardDiagram hA)
  obtain ⟨fr, hfr⟩ := SpinClass.exists_isLocalFrameOn
    (_root_.Manifold.Orientation.ofOther M.orientation)
  obtain ⟨p, hp⟩ := mk_surjective x.1
  obtain ⟨σ, τ, hσ, hτ⟩ := exists_perms_of_mk_eq hp
  set m := Fin.cast A.k_eq_one.symm 0
  have hH : closure A.side ∪ A.sideᶜ = univ :=
    eq_univ_of_subset (union_subset_union_left _ subset_closure) (union_compl_self A.side)
  have hxα : ∀ k, (A.map ∘ p) k ∈ range (A.map ∘ A.diagram.lower (σ k)) := fun k => by
    rw [range_comp]
    exact mem_image_of_mem _ (hσ k)
  have hxβ : ∀ k, (A.map ∘ p) k ∈ range (A.map ∘ A.diagram.upper (τ k)) := fun k => by
    rw [range_comp]
    exact mem_image_of_mem _ (hτ k)
  obtain ⟨v, hv, hball⟩ := SpinClass.exists_isBallChange hw hH σ τ hxα hxβ
    (A.map_mem_level (A.diagram.w m)) (fun i => (A.map_basepoint_notMem i m).1)
    fun i => (A.map_basepoint_notMem i m).2
  refine ⟨_, ⟨p, hp, SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v, hv, hball, rfl⟩⟩, ?_⟩
  rintro t ⟨p', hp', ht⟩
  obtain ⟨π, rfl⟩ := (mk_eq_mk_iff p p').1 (hp.trans hp'.symm)
  have ht' := SpinClass.isGeneratorSpinClass_comp_perm π.symm ht
  rw [show (A.map ∘ (p ∘ π)) ∘ π.symm = A.map ∘ p from funext fun k => by simp] at ht'
  exact SpinClass.isGeneratorSpinClass_unique hfr hH
    (fun i => A.continuous_map_comp (A.diagram.lower_isSmoothEmbedding i))
    (fun i => A.continuous_map_comp (A.diagram.upper_isSmoothEmbedding i)) σ τ hxα hxβ
    (A.map_mem_level (A.diagram.w m)) (fun i => (A.map_basepoint_notMem i m).1)
    (fun i => (A.map_basepoint_notMem i m).2) ht'
    (SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v, hv, hball, rfl⟩)

end FloerAnalysis.MOV.Stage
