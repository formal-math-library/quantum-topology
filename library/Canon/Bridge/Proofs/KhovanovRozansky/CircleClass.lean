import Canon.Bridge.Proofs.KhovanovRozansky.StepClass
import Canon.Bridge.Proofs.Knot.Movie.CircleData

/-!
# The morphisms of births and deaths

A birth or a death between frames has the morphism of a dressed step that underlies it.

## Main results

* `Knot.IsBirthStep.isDressedClass`, `Knot.IsDeathStep.isDressedClass`.
-/

noncomputable section

open Canon.LinkHomology Canon.LinkHomology.KhovanovRozansky
open scoped Manifold
open CategoryTheory

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {n : ℕ} (hn : 0 < n)
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- A birth has the morphism of a birth of a free circle followed by a relabelling. -/
theorem IsBirthStep.isDressedClass (hk : s.kind = .birth) (h : IsBirthStep F G E s) :
    _root_.KhovanovRozansky.IsDressedClass s (_root_.KhovanovRozansky.frameClass hn F G E) := by
  obtain ⟨T, b, L, W, M, hT, hb0, hb1, hL, hw₁, hw₂, hμ⟩ := h.exists_underlies hk
  refine ⟨_, hμ, fun ρ₀ χ ρ₁ hρ₀ hχ hρ₁ => ?_⟩
  obtain ⟨ρ, hρ, -⟩ := exists_isStepMap_relabel n (identityRelabelling (Y.1.toLinkDiagram Y.2))
  obtain ⟨a, ha, rfl⟩ := hρ.exists_eq_smul_id rfl rfl
  let J : Canon.LinkHomology.Movie T 0 F.toDrawing 1 G.toDrawing :=
    ((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ hb0 hL hw₁).cons _ hb1 T.slice_one hw₂
  have hJ : IsMovieMap n J (GradedMap.comp (GradedMap.comp (GradedMap.id n _) χ) ρ₁) := by
    unfold IsMovieMap
    refine ⟨_, _, ?_, hρ₁, rfl⟩
    unfold IsMovieMap
    refine ⟨_, _, ?_, hχ, rfl⟩
    unfold IsMovieMap
    rfl
  refine (cobordismClass_eq_of_movie hn hT J ⟨fun _ _ => rfl, fun _ => rfl⟩
    ⟨fun _ _ => rfl, fun _ => rfl⟩ hJ hρ₀ hρ).trans ?_
  simp only [GradedMap.toProjHom_comp, GradedMap.toProjHom_smul ha, GradedMap.toProjHom_id]
  simp only [Category.id_comp, Category.comp_id]

/-- A death has the morphism of a relabelling followed by a death of a free circle. -/
theorem IsDeathStep.isDressedClass (hk : s.kind = .death) (h : IsDeathStep F G E s) :
    _root_.KhovanovRozansky.IsDressedClass s (_root_.KhovanovRozansky.frameClass hn F G E) := by
  obtain ⟨T, b, L, W, M, hT, hb0, hb1, hL, hw₁, hw₂, hμ⟩ := h.exists_underlies hk
  refine ⟨_, hμ, fun ρ₀ χ ρ₁ hρ₀ hχ hρ₁ => ?_⟩
  obtain ⟨ρ, hρ, -⟩ := exists_isStepMap_relabel n (identityRelabelling (X.1.toLinkDiagram X.2))
  obtain ⟨a, ha, rfl⟩ := hρ.exists_eq_smul_id rfl rfl
  let J : Canon.LinkHomology.Movie T 0 F.toDrawing 1 G.toDrawing :=
    ((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ hb0 hL hw₁).cons _ hb1 T.slice_one hw₂
  have hJ : IsMovieMap n J (GradedMap.comp (GradedMap.comp (GradedMap.id n _) ρ₀) χ) := by
    unfold IsMovieMap
    refine ⟨_, _, ?_, hχ, rfl⟩
    unfold IsMovieMap
    refine ⟨_, _, ?_, hρ₀, rfl⟩
    unfold IsMovieMap
    rfl
  refine (cobordismClass_eq_of_movie hn hT J ⟨fun _ _ => rfl, fun _ => rfl⟩
    ⟨fun _ _ => rfl, fun _ => rfl⟩ hJ hρ hρ₁).trans ?_
  simp only [GradedMap.toProjHom_comp, GradedMap.toProjHom_smul ha, GradedMap.toProjHom_id]
  simp only [Category.id_comp, Category.assoc]

end Knot

end
