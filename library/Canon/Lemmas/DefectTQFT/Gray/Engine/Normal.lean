/-
Morphisms in normal form.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.EndPush
import Canon.Lemmas.DefectTQFT.Gray.Engine.BallSeat
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Regular

/-!
# Morphisms in normal form

A morphism of the category of defect bordisms is pictured when one of its bordisms is. It is in
normal form when it is pictured in a flat bent picture in the unit cube with its outgoing end
exactly on the boundary and its incoming end deep inside. Two morphisms in normal form are equal
as soon as a homeomorphism of the cube carries one picture to the other: the symmetry that it
leaves on the boundary is turned away.

## Main definitions and results

* `DefectTQFT.IsPicturedHom`, `DefectTQFT.IsNormal`.
* `DefectTQFT.IsSphereSymmetry.of_cubeMap`, `DefectTQFT.IsNormal.eq_of_map`.
* `DefectTQFT.DefectBordism.isNormal_of_push`: normal forms of balls.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {M N : DefectObj D}

/-- One of the bordisms of a morphism is pictured in the marks with the given places of its
ends. -/
def IsPicturedHom (f : M ⟶ N) (X : Set (Fin 3 → ℝ)) (μ : (Fin 3 → ℝ) → Mark D.Label)
    (ρ : M.complex.Space → Fin 3 → ℝ) (σ : N.complex.Space → Fin 3 → ℝ) : Prop :=
  ∃ W : DefectBordism M N, W.toHom = f ∧ W.toPrebordism.IsPictured X μ ρ σ

/-- Morphisms pictured in the same way are equal. -/
theorem IsPicturedHom.unique {f g : M ⟶ N} {X : Set (Fin 3 → ℝ)}
    {μ : (Fin 3 → ℝ) → Mark D.Label} {ρ : M.complex.Space → Fin 3 → ℝ}
    {σ : N.complex.Space → Fin 3 → ℝ} (h : IsPicturedHom f X μ ρ σ)
    (h' : IsPicturedHom g X μ ρ σ) : f = g := by
  obtain ⟨W, rfl, hW⟩ := h
  obtain ⟨V, rfl, hV⟩ := h'
  exact DefectBordism.toHom_eq_of_isDrawn hW hV

/-- The morphism is pictured in a bent picture in the unit cube, flat with margin `δ`, with
the incoming end at `ρ`, deeper than `2 δ`, and the outgoing end at `ψ` on the boundary. -/
structure IsNormal (f : M ⟶ N) (δ : ℝ) (ψ : N.complex.Space → Fin 3 → ℝ) (X : Set (Fin 3 → ℝ))
    (μ : (Fin 3 → ℝ) → Mark D.Label) (ρ : M.complex.Space → Fin 3 → ℝ) : Prop where
  margin_pos : 0 < δ
  margin_le : δ ≤ 1 / 4
  mem_cube : ∀ q ∈ X, ∀ i, q i ∈ Icc (0 : ℝ) 1
  mem_of_depth : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) → cubeDepth q ≤ 2 * δ → q ∈ X
  isRegular : IsBentPicture μ X
  isDiagram : IsSphereDiagram δ μ
  mem_frontier : ∀ x, ψ x ∈ cubeFrontier (Fin 3)
  depth_le : ∀ x, (∀ i, ρ x i ∈ Icc (0 : ℝ) 1) ∧ 2 * δ ≤ cubeDepth (ρ x)
  pictured : IsPicturedHom f X μ ρ ψ

/-- A homeomorphism of space that keeps the cube and its faces and, on the four marked faces, the
lines of the first coordinate leaves a symmetry on the boundary. -/
theorem IsSphereSymmetry.of_cubeMap {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hT : IsPiecewiseAffine T)
    (hT' : IsPiecewiseAffine T.symm) (hc : IsCubeMap T) (hc' : IsCubeMap T.symm)
    (hl : ∀ k : Fin 2 × Bool, ∀ q ∈ cubeFacet (k.1.succ, k.2),
      ∀ q' ∈ cubeFacet (k.1.succ, k.2), (∀ j, j ≠ 0 → q' j = q j) →
        ∀ j, j ≠ 0 → T q' j = T q j) :
    IsSphereSymmetry T T.symm where
  lines := hl
  facetPair π := by
    have key : ∀ {g : (Fin 3 → ℝ) → Fin 3 → ℝ}, IsCubeMap g → ∀ r : Fin 3 × Bool,
        MapsTo g (cubeFacet π ∩ cubeFacet r) (cubeFacet r) := by
      rintro g hg ⟨i, c⟩ q ⟨-, hq⟩
      refine ⟨hg.mapsTo hq.1, ?_⟩
      cases c
      · exact hg.face_zero q hq.1 i hq.2
      · exact hg.face_one q hq.1 i hq.2
    exact ⟨hT.piecewiseAffineOn _, hT'.piecewiseAffineOn _, key hc, key hc',
      fun q _ => T.symm_apply_apply q, fun q _ => T.apply_symm_apply q⟩

variable {f g : M ⟶ N} {δ δ' : ℝ} {ψ : N.complex.Space → Fin 3 → ℝ} {X Y : Set (Fin 3 → ℝ)}
  {μ ν : (Fin 3 → ℝ) → Mark D.Label} {ρ ρ' : M.complex.Space → Fin 3 → ℝ}

/-- Points of the boundary belong to the picture of a normal form. -/
theorem IsNormal.frontier_subset (h : IsNormal f δ ψ X μ ρ) : cubeFrontier (Fin 3) ⊆ X :=
  fun p hp => by
    obtain ⟨hp', hd⟩ := mem_cubeBoundary_iff.1 (mem_cubeFrontier.1 hp)
    exact h.mem_of_depth p hp' (hd.trans_le (by linarith [h.margin_pos]))

/-- Normal forms carried to one another by a homeomorphism of the cube are equal. -/
theorem IsNormal.eq_of_map (hf : IsNormal f δ ψ X μ ρ) (hg : IsNormal g δ' ψ Y ν ρ')
    {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hT : KeepsMarks T X μ ν) (hX : T '' X = Y)
    (hc : IsCubeMap T) (hc' : IsCubeMap T.symm)
    (hl : ∀ k : Fin 2 × Bool, ∀ q ∈ cubeFacet (k.1.succ, k.2),
      ∀ q' ∈ cubeFacet (k.1.succ, k.2), (∀ j, j ≠ 0 → q' j = q j) →
        ∀ j, j ≠ 0 → T q' j = T q j)
    (hend : ∀ p ∈ cubeFrontier (Fin 3), (μ p).stratum = (ν p).stratum)
    (hρ : ∀ x, T (ρ x) = ρ' x) : f = g := by
  obtain ⟨W, rfl, hW⟩ := hf.pictured
  have hvol := hg.isRegular.isTame.isVolume
  have hd : δ' ≤ 2 * δ' := by linarith [hg.margin_pos]
  have h₁ := (hW.push hT hX hvol).congr_places (ρ₁ := ρ') (σ₁ := fun x => T (ψ x)) hρ fun _ => rfl
  refine IsPicturedHom.unique ⟨W, rfl, h₁.of_symmetry hg.isDiagram hg.margin_pos hg.margin_le
    (IsSphereSymmetry.of_cubeMap hT.isPiecewiseAffine hT.isPiecewiseAffine_symm hc hc' hl)
    (fun p hp => ?_) hg.mem_cube
    (fun q hq hq' => hg.mem_of_depth q hq (hq'.le.trans hd)) hvol hf.mem_frontier
    fun x => ⟨(hg.depth_le x).1, hd.trans (hg.depth_le x).2⟩⟩ hg.pictured
  exact (hT.stratum_eq p (hf.frontier_subset hp)).trans (hend p hp)

/-- A ball pictured with its outgoing end at a symmetry of the sphere, pushed by a homeomorphism
onto a flat bent picture that shows the sphere on the boundary, is in normal form. -/
theorem DefectBordism.isNormal_of_push {W : DefectBordism M N}
    {σ : N.complex.Space → Fin 3 → ℝ} (hW : W.toPrebordism.IsPictured X μ ρ σ)
    {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hT : KeepsMarks T X μ ν) (hX : T '' X = Y)
    {e e' : (Fin 3 → ℝ) → Fin 3 → ℝ} (he : IsSphereSymmetry e e')
    (hσ : ∀ x, T (σ x) = e (ψ x)) (h0 : 0 < δ) (h1 : δ ≤ 1 / 4)
    (hY : ∀ q ∈ Y, ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (hY' : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) → cubeDepth q ≤ 2 * δ → q ∈ Y)
    (hreg : IsBentPicture ν Y) (hν : IsSphereDiagram δ ν)
    (hkeep : ∀ p ∈ cubeFrontier (Fin 3), (ν (e p)).stratum = (ν p).stratum)
    (hψ : ∀ x, ψ x ∈ cubeFrontier (Fin 3))
    (hρ : ∀ x, (∀ i, T (ρ x) i ∈ Icc (0 : ℝ) 1) ∧ 2 * δ ≤ cubeDepth (T (ρ x))) :
    IsNormal W.toHom δ ψ Y ν fun x => T (ρ x) where
  margin_pos := h0
  margin_le := h1
  mem_cube := hY
  mem_of_depth := hY'
  isRegular := hreg
  isDiagram := hν
  mem_frontier := hψ
  depth_le := hρ
  pictured := ⟨W, rfl, ((hW.push hT hX hreg.isTame.isVolume).congr_places (fun _ => rfl)
    hσ).of_symmetry hν h0 h1 he hkeep hY
    (fun q hq hq' => hY' q hq (hq'.le.trans (by linarith))) hreg.isTame.isVolume hψ
    fun x => ⟨(hρ x).1, le_trans (by linarith) (hρ x).2⟩⟩

end DefectTQFT
