/-
Isotopies of graphs in manifolds can be run backwards and composed.
-/
import Canon.Topology.ManifoldGraph.Basic

/-!
# Isotopies of graphs in manifolds

* `ComplementaryLemmas.isotopySymm`, `ComplementaryLemmas.isotopyTrans`: the reverse of an isotopy and the
  composite of two, with the correspondence of the pieces and of their directions.
* `ComplementaryLemmas.exists_isotopy_edge`, `ComplementaryLemmas.edge_isotopy_end`: an isotopy carries edges to
  edges and their ends to ends.
-/

open Set
open scoped Manifold ContDiff

namespace ComplementaryLemmas

open ManifoldGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Γ Γ' Γ'' : ManifoldGraph I M}

/-- A change of parameters is injective. -/
theorem reparametrizes_injOn {r : Bool} {φ : ℝ → ℝ} {s : Set ℝ} (h : Reparametrizes r φ s) :
    InjOn φ s := by
  cases r
  · exact StrictMonoOn.injOn h
  · exact StrictAntiOn.injOn h

/-- A map which carries one piece onto another can be reversed. -/
theorem carriesOnto_symm {f g : M → M} (hgf : ∀ x, g (f x) = x) {c : Fin Γ.nE ⊕ Fin Γ.nC}
    {c' : Fin Γ'.nE ⊕ Fin Γ'.nC} {r : Bool} (h : Γ.CarriesOnto Γ' f c c' r) :
    Γ'.CarriesOnto Γ g c' c r := by
  obtain ⟨φ, hφ, him, heq⟩ := h
  have hpre : ∀ t ∈ Γ'.dom c', ∃ s ∈ Γ.dom c, φ s = t := fun t ht => him.symm.subset ht
  choose! ψ hψ using hpre
  refine ⟨ψ, ?_, ?_, fun t ht => ?_⟩
  · cases r <;> intro a ha b hb hab <;> by_contra hle <;> rw [not_lt] at hle
    · have := StrictMonoOn.monotoneOn hφ (hψ b hb).1 (hψ a ha).1 hle
      rw [(hψ a ha).2, (hψ b hb).2] at this
      exact (this.trans_lt hab).false
    · have := StrictAntiOn.antitoneOn hφ (hψ a ha).1 (hψ b hb).1 hle
      rw [(hψ a ha).2, (hψ b hb).2] at this
      exact (this.trans_lt hab).false
  · refine Subset.antisymm (image_subset_iff.2 fun t ht => (hψ t ht).1) fun s hs => ?_
    have hmem : φ s ∈ Γ'.dom c' := him.subset ⟨s, hs, rfl⟩
    exact ⟨φ s, hmem, reparametrizes_injOn hφ (hψ _ hmem).1 hs (hψ _ hmem).2⟩
  · have := heq (ψ t) (hψ t ht).1
    rw [(hψ t ht).2] at this
    rw [← this, hgf]

/-- Maps which carry pieces onto pieces can be composed. -/
theorem carriesOnto_trans {f g k : M → M} (hk : ∀ x, k x = g (f x)) {c : Fin Γ.nE ⊕ Fin Γ.nC}
    {c' : Fin Γ'.nE ⊕ Fin Γ'.nC} {c'' : Fin Γ''.nE ⊕ Fin Γ''.nC} {r r' : Bool}
    (h : Γ.CarriesOnto Γ' f c c' r) (h' : Γ'.CarriesOnto Γ'' g c' c'' r') :
    Γ.CarriesOnto Γ'' k c c'' (r ^^ r') := by
  obtain ⟨φ, hφ, him, heq⟩ := h
  obtain ⟨ψ, hψ, him', heq'⟩ := h'
  have hmaps : MapsTo φ (Γ.dom c) (Γ'.dom c') := fun s hs => him.subset ⟨s, hs, rfl⟩
  refine ⟨ψ ∘ φ, ?_, by rw [image_comp, him, him'], fun t ht => ?_⟩
  · cases r <;> cases r'
    · exact fun x hx y hy hxy => hψ (hmaps hx) (hmaps hy) (hφ hx hy hxy)
    · exact fun x hx y hy hxy => hψ (hmaps hx) (hmaps hy) (hφ hx hy hxy)
    · exact fun x hx y hy hxy => hψ (hmaps hy) (hmaps hx) (hφ hx hy hxy)
    · exact fun x hx y hy hxy => hψ (hmaps hy) (hmaps hx) (hφ hx hy hxy)
  · rw [hk, heq t ht, heq' _ (hmaps ht)]
    rfl

/-- An isotopy run backwards. -/
def isotopySymm (h : Γ.Isotopy Γ') : Γ'.Isotopy Γ where
  toFun t := (h.toFun 1).symm.trans (h.toFun (unitInterval.symm t))
  continuous_uncurry := h.continuous_uncurry.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((h.toFun 1).symm.continuous.comp continuous_snd))
  toFun_zero := by
    rw [unitInterval.symm_zero]
    exact Homeomorph.ext fun x => (h.toFun 1).apply_symm_apply x
  fix_boundary t x hx := by
    have h1 : (h.toFun 1).symm x = x :=
      (h.toFun 1).injective (by rw [(h.toFun 1).apply_symm_apply, h.fix_boundary 1 x hx])
    rw [Homeomorph.trans_apply, h1]
    exact h.fix_boundary _ x hx
  image_V := by
    rw [unitInterval.symm_one, h.toFun_zero, ← h.image_V, image_image]
    simp
  σ := h.σ.symm
  rev c := h.rev (h.σ.symm c)
  reparam c := by
    have := h.reparam (h.σ.symm c)
    rw [Equiv.apply_symm_apply] at this
    exact carriesOnto_symm (fun x => by
      rw [unitInterval.symm_one, h.toFun_zero]
      exact (h.toFun 1).symm_apply_apply x) this

/-- The composite of two isotopies, run at the same time. -/
def isotopyTrans (h : Γ.Isotopy Γ') (k : Γ'.Isotopy Γ'') : Γ.Isotopy Γ'' where
  toFun t := (h.toFun t).trans (k.toFun t)
  continuous_uncurry := k.continuous_uncurry.comp (continuous_fst.prodMk h.continuous_uncurry)
  toFun_zero := by
    rw [h.toFun_zero, k.toFun_zero]
    rfl
  fix_boundary t x hx := by
    rw [Homeomorph.trans_apply, h.fix_boundary t x hx, k.fix_boundary t x hx]
  image_V := by
    rw [← k.image_V, ← h.image_V, image_image]
    rfl
  σ := h.σ.trans k.σ
  rev c := h.rev c ^^ k.rev (h.σ c)
  reparam c := carriesOnto_trans (f := h.toFun 1) (g := k.toFun 1) (fun _ => rfl) (h.reparam c)
    (k.reparam (h.σ c))

/-- The constant isotopy. -/
def isotopyRefl (Γ : ManifoldGraph I M) : Γ.Isotopy Γ where
  toFun _ := Homeomorph.refl M
  continuous_uncurry := continuous_snd
  toFun_zero := rfl
  fix_boundary _ _ _ := rfl
  image_V := by simp
  σ := Equiv.refl _
  rev _ := false
  reparam _ := ⟨id, strictMonoOn_id, image_id _, fun _ _ => rfl⟩

/-- An isotopy carries edges to edges: an edge does not become a loop. -/
theorem exists_isotopy_edge (h : Γ.Isotopy Γ') (i : Fin Γ.nE) :
    ∃ j : Fin Γ'.nE, h.σ (.inl i) = .inl j := by
  rcases hj : h.σ (.inl i) with j | j
  · exact ⟨j, rfl⟩
  obtain ⟨φ, hφ, him, -⟩ := h.reparam (.inl i)
  rw [hj] at him
  have him : φ '' Icc 0 1 = univ := him
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, φ s ≤ max (φ 0) (φ 1) := fun s hs => by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    cases hr : h.rev (.inl i) <;> rw [hr] at hφ
    · exact (StrictMonoOn.monotoneOn hφ hs h1 hs.2).trans (le_max_right _ _)
    · exact (StrictAntiOn.antitoneOn hφ h0 hs hs.1).trans (le_max_left _ _)
  obtain ⟨s, hs, hs'⟩ := him.symm.subset (mem_univ (max (φ 0) (φ 1) + 1))
  linarith [hb s hs]

/-- An isotopy carries the ends of an edge to the ends of its partner, in the recorded direction. -/
theorem edge_isotopy_end (h : Γ.Isotopy Γ') {i : Fin Γ.nE} {j : Fin Γ'.nE}
    (hij : h.σ (.inl i) = .inl j) (b : Bool) :
    Γ'.edge j (if b ^^ h.rev (.inl i) then 1 else 0) =
      h.toFun 1 (Γ.edge i (if b then 1 else 0)) := by
  obtain ⟨φ, hφ, him, heq⟩ := h.reparam (.inl i)
  rw [hij] at him heq
  have him : φ '' Icc 0 1 = Icc 0 1 := him
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨s, hs, hs0⟩ := him.symm.subset h0
  obtain ⟨t, ht, ht1⟩ := him.symm.subset h1
  have e0 := him.subset ⟨0, h0, rfl⟩
  have e1 := him.subset ⟨1, h1, rfl⟩
  have hb : (if b then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
  have key : φ (if b then 1 else 0) = if b ^^ h.rev (.inl i) then 1 else 0 := by
    cases hr : h.rev (.inl i) <;> rw [hr] at hφ
    · have hm := StrictMonoOn.monotoneOn hφ
      cases b
      · simpa using le_antisymm ((hm h0 hs hs.1).trans hs0.le) e0.1
      · simpa using le_antisymm e1.2 (ht1.symm.le.trans (hm ht h1 ht.2))
    · have hm := StrictAntiOn.antitoneOn hφ
      cases b
      · simpa using le_antisymm e0.2 (ht1.symm.le.trans (hm h0 ht ht.1))
      · simpa using le_antisymm ((hm hs h1 hs.2).trans hs0.le) e1.1
  rw [← key]
  exact (heq _ hb).symm

end ComplementaryLemmas
