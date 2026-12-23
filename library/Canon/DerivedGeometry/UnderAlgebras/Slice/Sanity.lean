import Canon.DerivedGeometry.Prestack
import Canon.DerivedGeometry.UnderAlgebras.Slice
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteEdges
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Tests for the infinity-category of algebras over an animated algebra

In every dimension the algebras over `A` are the arrows of animated algebras out of `A`, and their
maps are those that commute with the maps from `A`.

They form an ∞-category with a left fibration to the animated algebras and with an initial object
over `A`, and every other ∞-category of this kind is equivalent to it. Over the ground ring they are
the animated algebras. The integers are no algebra over the field with two elements.
-/

noncomputable section

namespace DerivedGeometry.UnderAlgebrasSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

variable {k : Type u} [CommRing k] {A B C : (animatedAlgebras k) _⦋0⦌}

/-- An edge out of `A`, as a vertex of the slice under `A`. -/
abbrev vertexOfEdge (e : Edge A B) : (animatedAlgebras.algebrasUnder A) _⦋0⦌ :=
  altSlice.edgeVertex A e

theorem forget_vertexOfEdge (e : Edge A B) : (altSlice.forget _).app _ (vertexOfEdge e) = B :=
  yonedaEquiv_const B

/-- In every dimension the algebras over `A` are the arrows of algebras out of `A`: a family of
them is a family of arrows that starts constantly at `A`. -/
theorem existsUnique_cylinder {Z : SSet.{u + 1}} (H : Z ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hH : ι₀ ≫ H = SSet.const A) :
    ∃! f : Z ⟶ animatedAlgebras.algebrasUnder A, (f ▷ Δ[1]) ≫ altSlice.cylinder A = H := by
  have e : (altSlice.lift ((snd _ _ ▷ Δ[1]) ≫ H) (ι₁ ≫ H)
      (by rw [ι₀_comp_assoc, hH, comp_const, comp_const]) (ι₁_comp_assoc _ _) ▷ Δ[1]) ≫
        altSlice.cylinder A = H := by
    rw [altSlice.lift_cylinder, ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight,
      Category.id_comp]
  refine ⟨_, e, fun f hf => altSlice.hom_ext_cylinder (hf.trans e.symm) ?_⟩
  rw [altSlice.lift_forget', ← altSlice.ι₁_cylinder, ← ι₁_comp_assoc, hf]

/-- The square on a triangle with its first vertex repeated. -/
def squareToTriangle : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun p => if p.2 = 0 then 0 else p.1.succ, fun p q h => by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (le_antisymm (h.2.trans h₂.le) (Fin.zero_le _)) h₁
    · exact Fin.succ_le_succ_iff.2 h.1⟩

theorem side_squareToTriangle (i : Fin 2) :
    ((stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ Δ[1]) ≫ squareToTriangle =
      snd _ _ ≫ stdSimplex.δ i.succ := by
  ext d ⟨z, t⟩
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  change ite (stdSimplex.asOrderHom t l = 0) 0
    (Fin.succAbove i (stdSimplex.asOrderHom z l)).succ =
    Fin.succAbove i.succ (stdSimplex.asOrderHom t l)
  generalize stdSimplex.asOrderHom t l = y
  generalize stdSimplex.asOrderHom z l = x
  revert i x y
  decide

theorem ι₁_squareToTriangle : ι₁ ≫ squareToTriangle.{u} = stdSimplex.δ 0 := by
  ext d t
  exact SSet.stdSimplex.ext _ _ fun l => rfl

theorem ι₀_squareToTriangle : ι₀ ≫ squareToTriangle.{u} =
    SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext d t
  exact SSet.stdSimplex.ext _ _ fun l => rfl

/-- The maps of algebras over `A` are the maps that commute with the maps from `A`. -/
theorem exists_edge_iff (a : Edge A B) (b : Edge A C) (c : Edge B C) :
    (∃ m : Edge (X := animatedAlgebras.algebrasUnder A) (vertexOfEdge a) (vertexOfEdge b),
      (altSlice.forget _).app _ m.edge = c.edge) ↔ Nonempty (Edge.CompStruct a c b) := by
  have := animatedAlgebras.quasicategory k
  constructor
  · rintro ⟨m, hm⟩
    let M : Δ[1] ⟶ animatedAlgebras.algebrasUnder A := SSet.yonedaEquiv.symm m.edge
    let φ : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k := (M ▷ Δ[1]) ≫ altSlice.cylinder A
    have side : ∀ (i : Fin 2) {D : (animatedAlgebras k) _⦋0⦌} (e : Edge A D),
        (animatedAlgebras.algebrasUnder A).δ i m.edge = altSlice.edgeVertex A e →
        (stdSimplex.δ i ▷ Δ[1]) ≫ φ = snd _ _ ≫ yonedaEquiv.symm e.edge := by
      intro i D e h
      rw [← altSlice.edgeVertex_cylinder, ← h, ← comp_whiskerRight_assoc]
      refine congrArg (fun g => (g ▷ Δ[1]) ≫ altSlice.cylinder A) (SSet.yonedaEquiv.injective ?_)
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have val : ∀ {X : SSet.{u + 1}} (e : X _⦋1⦌), (SSet.yonedaEquiv.symm e).app _
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) = e := fun e => by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    let z : (Δ[0] : SSet.{u + 1}) _⦋1⦌ := stdSimplex.const 0 0 _
    let e : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
    have ha : φ.app _ (squareEdge 0 0 0 1 le_rfl (Fin.zero_le _)).edge = a.edge :=
      (congrArg (φ.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))).trans
          ((congrArg (fun g => g.app _ (z, e)) (side 1 a m.src_eq)).trans (val a.edge))
    have hb : φ.app _ (squareEdge 1 0 1 1 le_rfl (Fin.zero_le _)).edge = b.edge :=
      (congrArg (φ.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))).trans
          ((congrArg (fun g => g.app _ (z, e)) (side 0 b m.tgt_eq)).trans (val b.edge))
    have h₀ : φ.app _ (squareEdge 0 0 1 0 (Fin.zero_le _) le_rfl).edge =
        (animatedAlgebras k).σ 0 A :=
      (congrArg (φ.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))).trans
          ((congrArg (fun g => g.app _ e) ((ι₀_comp_assoc M _).trans
            (congrArg (M ≫ ·) altSlice.ι₀_cylinder))).trans (InfinityCat.const_app_edge A _))
    have h₁ : φ.app _ (squareEdge 0 1 1 1 (Fin.zero_le _) le_rfl).edge = c.edge :=
      (congrArg (φ.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))).trans
          ((congrArg (fun g => g.app _ e) ((ι₁_comp_assoc M _).trans
            (congrArg (M ≫ ·) altSlice.ι₁_cylinder))).trans
              ((congrArg ((altSlice.forget _).app _) (val m.edge)).trans hm))
    let d : Edge A C := ((squareEdge 0 0 1 1 (Fin.zero_le _) (Fin.zero_le _)).map φ).ofEq
      (((squareEdge 0 0 0 1 le_rfl (Fin.zero_le _)).map φ).src_eq.symm.trans
        ((congrArg ((animatedAlgebras k).δ 1) ha).trans a.src_eq))
      (((squareEdge 1 0 1 1 le_rfl (Fin.zero_le _)).map φ).tgt_eq.symm.trans
        ((congrArg ((animatedAlgebras k).δ 0) hb).trans b.tgt_eq))
    have s : Edge.CompStruct (Edge.id A) b d := ((squareComp.{u + 1} 1 0).map φ).ofEq h₀ hb rfl
    have t : Edge.CompStruct a c d := ((squareComp.{u + 1} 0 1).map φ).ofEq ha h₁ rfl
    refine (TwoCells.nonempty_compStruct_iff _ _ _).2
      ((Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated).trans ?_)
    refine (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).symm.trans ?_
    exact (congrArg (fun g => g ≫ _) (Truncated.HomotopyCategory.homMk_id
      (V := (truncation 2).obj (animatedAlgebras k)) A)).trans (Category.id_comp _)
  · rintro ⟨s⟩
    let τ : Δ[2] ⟶ animatedAlgebras k := yonedaEquiv.symm s.simplex
    have hτ : ∀ i : Fin 3, stdSimplex.δ i ≫ τ =
        yonedaEquiv.symm ((animatedAlgebras k).δ i s.simplex) := fun i =>
      yonedaEquiv.injective <| by
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    obtain ⟨f, hf, -⟩ := existsUnique_cylinder (A := A) (squareToTriangle ≫ τ) (by
      rw [← Category.assoc, ι₀_squareToTriangle, const_comp]
      refine congrArg SSet.const (Eq.trans ?_ ((congrArg _ s.d₂).trans a.src_eq))
      have h0 : (stdSimplex.obj₀Equiv.symm 0 : (Δ[2] : SSet.{u + 1}) _⦋0⦌) =
          stdSimplex.objEquiv.symm (SimplexCategory.δ 1 ≫ SimplexCategory.δ 2) :=
        SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl
      rw [h0]
      exact (SSet.yonedaEquiv_symm_app_objEquiv_symm s.simplex _).trans
        (Functor.map_comp_apply _ (SimplexCategory.δ 2).op (SimplexCategory.δ 1).op _))
    have key : ∀ (i : Fin 2) {D : (animatedAlgebras k) _⦋0⦌} (e : Edge A D),
        (animatedAlgebras k).δ i.succ s.simplex = e.edge →
        (animatedAlgebras.algebrasUnder A).δ i (yonedaEquiv f) = vertexOfEdge e := by
      intro i D e he
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      refine (Equiv.eq_symm_apply _).1 ?_
      refine (existsUnique_cylinder (A := A)
        (snd _ _ ≫ yonedaEquiv.symm e.edge) ?_).unique ?_ ?_
      · rw [ι₀_snd_yonedaEquiv_symm, e.src_eq, (Equiv.eq_symm_apply _).2 (yonedaEquiv_const A)]
      · rw [comp_whiskerRight, Category.assoc, hf, ← Category.assoc, side_squareToTriangle,
          Category.assoc, hτ, he]
      · exact altSlice.edgeVertex_cylinder A e
    refine ⟨Edge.mk (yonedaEquiv f) (key 1 a s.d₂) (key 0 b s.d₁), ?_⟩
    refine (SSet.yonedaEquiv_comp f _).symm.trans ?_
    rw [← altSlice.ι₁_cylinder, ← ι₁_comp_assoc]
    refine Eq.trans (congrArg (fun g => SSet.yonedaEquiv (ι₁ ≫ g)) hf) ?_
    rw [← Category.assoc, ι₁_squareToTriangle, hτ, Equiv.apply_symm_apply, s.d₀]

/-- The algebras over `A` form an ∞-category, over the animated algebras by a left fibration. -/
theorem leftFibrations_forget :
    leftFibrations (altSlice.forget _ : animatedAlgebras.algebrasUnder A ⟶ animatedAlgebras k) ∧
      Quasicategory (animatedAlgebras.algebrasUnder A) :=
  have := animatedAlgebras.quasicategory k
  ⟨altSlice.leftFibrations_forget _, altSlice.quasicategory _⟩

/-- The initial algebra over `A` is `A`. -/
theorem isStronglyInitial_self :
    IsStronglyInitial (X := animatedAlgebras.algebrasUnder A) (vertexOfEdge (Edge.id A)) := by
  have := animatedAlgebras.quasicategory k
  have h : SSet.yonedaEquiv.symm (Edge.id A).edge = SSet.const A :=
    (Equiv.symm_apply_eq _).2
      (InfinityCat.const_app_edge A (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))).symm
  have e : vertexOfEdge (Edge.id A) = altSlice.coconeVertexOf (SSet.const A) A
      (comp_const _ _) (comp_const _ _) :=
    Subtype.ext (Prod.ext ((congrArg (snd _ _ ≫ ·) h).trans (comp_const _ _)) rfl)
  exact e ▸ HomInitial.isStronglyInitial_identity A

/-- The algebras over `A` lie over the animated algebras by a left fibration and have an initial
object over `A`. -/
theorem exists_leftFibrations_isStronglyInitial (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ F : animatedAlgebras.algebrasUnder A ⟶ animatedAlgebras k, leftFibrations F ∧
      ∃ s, F.app _ s = A ∧ IsStronglyInitial s :=
  ⟨altSlice.forget _, leftFibrations_forget.1, _, forget_vertexOfEdge _, isStronglyInitial_self⟩

/-- Every ∞-category with a left fibration to the animated algebras and an initial object over `A`
is equivalent to that of the algebras over `A`. -/
theorem exists_isEquivalence_of_isStronglyInitial {T : SSet.{u + 1}} {F : T ⟶ animatedAlgebras k}
    (hF : leftFibrations F) {t : T _⦋0⦌} (ht : IsStronglyInitial t) (hA : F.app _ t = A) :
    ∃ f : T ⟶ animatedAlgebras.algebrasUnder A,
      InfinityCat.IsEquivalence f ∧ f ≫ altSlice.forget _ = F := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, hf, h⟩ := leftFibrations_forget.1.exists_map_of_isStronglyInitial F ht
    (vertexOfEdge (Edge.id A)) ((forget_vertexOfEdge _).trans hA.symm)
  exact ⟨f, hF.isEquivalence_of_isStronglyInitial leftFibrations_forget.1 f hf ht
    (h ▸ isStronglyInitial_self), hf⟩

/-- Every animated algebra is an algebra over the ground ring in one way. -/
theorem trivialFibrations_forget_ground :
    trivialFibrations
      (X := animatedAlgebras.algebrasUnder (animatedAlgebras.ofAlgebra (k := k) k))
      (altSlice.forget _) := by
  have := animatedAlgebras.quasicategory k
  exact HomInitial.trivialFibrations_forget
    (animatedAlgebras.isStronglyInitial_ofAlgebra (k := k)).isHomInitial

/-- An animated algebra is an algebra over `A` in some way if and only if there is a map to it
from `A`. -/
theorem exists_forget_eq_iff :
    (∃ s : (animatedAlgebras.algebrasUnder A) _⦋0⦌, (altSlice.forget _).app _ s = B) ↔
      Nonempty (Edge A B) := by
  refine ⟨?_, fun ⟨e⟩ => ⟨vertexOfEdge e, forget_vertexOfEdge e⟩⟩
  rintro ⟨s, rfl⟩
  exact ⟨(homotopyEdge (altSlice.cylinder A) s).ofEq
    (by rw [altSlice.ι₀_cylinder, const_app_zero]) (by rw [altSlice.ι₁_cylinder])⟩

/-- The integers are no algebra over the field with two elements. -/
theorem forget_ne_int (s : (animatedAlgebras.algebrasUnder
    (animatedAlgebras.ofAlgebra (k := ℤ) (ZMod 2))) _⦋0⦌) :
    (altSlice.forget _).app _ s ≠ animatedAlgebras.ofAlgebra (k := ℤ) ℤ := by
  intro h
  obtain ⟨e⟩ := exists_forget_eq_iff.1 ⟨s, h⟩
  obtain ⟨i⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := ℤ) ℤ
  obtain ⟨j⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := ℤ) (ZMod 2)
  let g : ZMod 2 →+* ℤ :=
    (j.inv ≫ nerve.homEquiv (e.map (animatedAlgebras.piZero ℤ)) ≫ i.hom).hom.toRingHom
  have h2 : g (1 + 1) = 1 + 1 := by rw [map_add, map_one]
  rw [show (1 + 1 : ZMod 2) = 0 from rfl, map_zero] at h2
  exact absurd h2 (by decide)

end DerivedGeometry.UnderAlgebrasSanity

end
