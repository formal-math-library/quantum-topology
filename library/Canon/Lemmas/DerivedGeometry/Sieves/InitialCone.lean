import Canon.Lemmas.DerivedGeometry.Sieves.Basic
import Canon.Lemmas.DerivedGeometry.Sieves.PointsLocality
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Cones with initial vertex and the arrows they generate

Let a cone with an initial vertex map to a quasicategory `L` over `B`, the vertex to an initial
one, and let its discrete base satisfy the hypotheses of descent to the objects it generates.
Then a left fibration over `B` restricts by a trivial fibration to those objects exactly when it is
local along the inclusion of the base in the cone.

## Main results

* `InfinityCat.LeftLocalization.fullSubcomplex_exists_eq_iSup`.
* `InfinityCat.LeftLocalization.restricts_iff_isLocalAlong_cone`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {B L D N : SSet.{u}} {M : Over B}

/-- The objects receiving maps from some members of a family form the union of those receiving
maps from each. -/
theorem fullSubcomplex_exists_eq_iSup [SSet.Quasicategory L] {ι : Type*} (v : ι → L _⦋0⦌) :
    fullSubcomplex L {z | ∃ i, Nonempty (SSet.Edge (v i) z)} =
      ⨆ i, fullSubcomplex L (receiving (v i)) := by
  refine le_antisymm ?_ (iSup_le fun i _ _ hx w => ⟨i, hx w⟩)
  intro m x hx
  obtain ⟨i, ⟨e⟩⟩ := hx (SimplexCategory.const ⦋0⦌ m.unop 0)
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  refine ⟨i, fun w => ?_⟩
  let j := w.toOrderHom 0
  let θ : ⦋1⦌ ⟶ m.unop := SimplexCategory.mkOfLe 0 j (Fin.zero_le _)
  have h₀ : L.δ 1 (L.map θ.op x) = L.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x := by
    refine (Functor.map_comp_apply L θ.op (SimplexCategory.δ 1).op x).symm.trans
      (congrArg (fun φ => L.map φ x) (congrArg Quiver.Hom.op ?_))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q => by fin_cases q; rfl))
  have h₁ : L.δ 0 (L.map θ.op x) = L.map w.op x := by
    refine (Functor.map_comp_apply L θ.op (SimplexCategory.δ 0).op x).symm.trans
      (congrArg (fun φ => L.map φ x) (congrArg Quiver.Hom.op ?_))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q => by fin_cases q; rfl))
  exact ⟨(TwoCells.exists_homMk_eq (SSet.Truncated.HomotopyCategory.homMk e.toTruncated ≫
    SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk _ h₀ h₁).toTruncated)).choose⟩

variable [SSet.Quasicategory L] (p : L ⟶ B)

/-- **Descent along the generated objects is locality along the cone.** -/
theorem restricts_iff_isLocalAlong_cone (hM : SSet.leftFibrations M.hom) (r : D ⟶ N) (φ : N ⟶ L)
    {star : N _⦋0⦌} (hstar : IsStronglyInitial star) (hφ : IsStronglyInitial (φ.app _ star))
    (hD : IsDiscrete D) [Finite (D _⦋0⦌)] (Z : Set (L _⦋0⦌))
    (hinit : ∀ x, IsStronglyInitial
      (X := (fullSubcomplex L (receiving ((r ≫ φ).app _ x)) : SSet.{u}))
      ⟨(r ≫ φ).app _ x, (vertex_mem_fullSubcomplex_iff _).2 ⟨SSet.Edge.id _⟩⟩)
    (hPZ : ∀ x y, x ≠ y → receiving ((r ≫ φ).app _ x) ∩ receiving ((r ≫ φ).app _ y) ⊆ Z)
    (hZ : ∀ z ∈ Z, ∀ (n : ℕ) (u : (∂Δ[n] : SSet.{u}) ⟶ M.left),
      u ≫ M.hom = SSet.const (p.app _ z) →
        ∃ w : Δ[n] ⟶ M.left, ∂Δ[n].ι ≫ w = u ∧ w ≫ M.hom = SSet.const (p.app _ z)) :
    Restricts (subι p (fullSubcomplex L {z | ∃ x, Nonempty (SSet.Edge ((r ≫ φ).app _ x) z)})) M ↔
      SSet.IsLocalAlong (Over.homMk r rfl :
        Over.mk (r ≫ φ ≫ p) ⟶ Over.mk (φ ≫ p)) M := by
  rw [fullSubcomplex_exists_eq_iSup, SSet.restricts_iff_isLocalAlong hM]
  let f := r ≫ φ
  let R : L.Subcomplex := ⨆ x, fullSubcomplex L (receiving (f.app _ x))
  have hfR : SSet.Subcomplex.range f ≤ R := by
    rw [range_eq_iSup_points f hD]
    refine iSup_mono fun x => range_le_fullSubcomplex _ fun a => ?_
    exact (congrArg (· ∈ receiving (f.app _ x)) (SSet.const_app_vertex (f.app _ x) a)).mpr
      ⟨SSet.Edge.id _⟩
  let f' : D ⟶ (R : SSet.{u}) :=
    SSet.Subcomplex.toRange f ≫ SSet.Subcomplex.homOfLE hfR
  have hf' : f' ≫ R.ι = f := by
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.toRange_ι]
  let DR : Over.mk (r ≫ φ ≫ p) ⟶ Over.mk (R.ι ≫ p) :=
    Over.homMk f' (by dsimp; rw [reassoc_of% hf']; rfl)
  have hDR : SSet.IsLocalAlong DR M := isLocalAlong_receiving p f hM hD Z hinit hPZ hZ f' hf'
  let NL : Over.mk (φ ≫ p) ⟶ Over.mk p := Over.homMk φ rfl
  have hNL : SSet.IsLocalAlong NL M := by
    let iN : Over.mk (SSet.yonedaEquiv.symm star ≫ φ ≫ p) ⟶ Over.mk (φ ≫ p) :=
      Over.homMk (SSet.yonedaEquiv.symm star) rfl
    refine SSet.IsLocalAlong.of_comp_left
      (SSet.isLocalAlong_of_leftAnodyne iN hstar.leftAnodyne hM)
      (SSet.isLocalAlong_of_leftAnodyne (iN ≫ NL) ?_ hM)
    have e : (iN ≫ NL).left = SSet.yonedaEquiv.symm (φ.app _ star) :=
      SSet.yonedaEquiv_symm_comp _ _
    exact e ▸ hφ.leftAnodyne
  let g : Over.mk (r ≫ φ ≫ p) ⟶ Over.mk (φ ≫ p) := Over.homMk r rfl
  have sq : DR ≫ subι p R = g ≫ NL := Over.OverMorphism.ext hf'
  constructor
  · intro h
    have h' : SSet.IsLocalAlong (DR ≫ subι p R) M := hDR.comp h
    rw [sq] at h'
    exact SSet.IsLocalAlong.of_comp_right hNL h'
  · intro h
    have h' : SSet.IsLocalAlong (g ≫ NL) M := SSet.IsLocalAlong.comp (g := g) h hNL
    rw [← sq] at h'
    exact SSet.IsLocalAlong.of_comp_left hDR h'

end InfinityCat.LeftLocalization

end
