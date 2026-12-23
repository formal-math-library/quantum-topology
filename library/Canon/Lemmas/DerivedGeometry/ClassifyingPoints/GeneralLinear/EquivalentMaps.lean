import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.Loops
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas

/-!
# Equivalent maps to the classifying stack of a group of matrices

Let the points of `G = Spec H` act by invertible matrices, naturally in the algebra.  The family of
free modules of the trivial torsors extends to every classifying stack `pt/G`, so if two families of
trivial torsors become naturally equivalent there, their matrices are conjugate.  In particular an
automorphism that is the identity in one family has the unit matrix in the other.

## Main results

* `DerivedGeometry.Frame.nonempty_iso_torsorMatrices`: the matrices of equivalent families.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

namespace Frame

variable {k : Type u} [Field k] [CharZero k] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The matrices respect composition, also of edges whose ends are free families by an equation. -/
theorem edgeMatrix_ofEq_comp [Quasicategory (singleModuleFamilies k)]
    {R S T : (frameModules k ι).Obj} {x y z : (singleModuleFamilies k) _⦋0⦌}
    (hx : x = freeVertex R) (hy : y = freeVertex S) (hz : z = freeVertex T) {e₁ : SSet.Edge x y}
    {e₂ : SSet.Edge y z} {e₃ : SSet.Edge x z}
    (h : homMk e₁.toTruncated ≫ homMk e₂.toTruncated = homMk e₃.toTruncated) :
    edgeMatrix (e₁.ofEq hx hy) ≫ edgeMatrix (e₂.ofEq hy hz) = edgeMatrix (e₃.ofEq hx hz) := by
  subst hx hy hz
  exact edgeMatrix_comp _ _ _ h

/-- The matrix of an identity, also at a free family by an equation. -/
theorem edgeMatrix_ofEq_id {R : (frameModules k ι).Obj} {x : (singleModuleFamilies k) _⦋0⦌}
    (hx : x = freeVertex R) : edgeMatrix ((SSet.Edge.id x).ofEq hx hx) = 𝟙 _ := by
  subst hx
  exact edgeMatrix_id R

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : ∀ R : CommAlgCat.{u} k, (affineGroupFunctor k H).obj R →* (Matrix ι ι R)ˣ)
  (hρ : IsNaturalAction ρ)

/-- **Families of trivial torsors that are equivalent in a classifying stack have conjugate
matrices.** -/
theorem nonempty_iso_torsorMatrices {BG : Over (animatedAlgebras k)}
    {η : classifyingPoints k H ⟶ BG} (hη : IsUniversalMapTo IsDerivedStack η)
    {J : Type (u + 1)} [Category.{u} J] {α β : J ⥤ TrivialTorsors k H}
    (h : AreNaturallyEquivalent (nerveMap α ≫ η.left) (nerveMap β ≫ η.left)) :
    Nonempty (α ⋙ torsorMatrices ρ hρ ≅ β ⋙ torsorMatrices ρ hρ) := by
  have := animatedAlgebras.quasicategory k
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  obtain ⟨L, F, hL, hF⟩ := exists_torsorFamily ρ hρ
  obtain ⟨S, hS, Φ, hΦ, hΦp⟩ := exists_singleModuleStack hT
    fun R S φ hφ X hX hR => (sections_clauses_of_conerve hX hφ hR).2.2.2.1
  have := hS.1.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  have : Quasicategory (singleModuleFamilies k) := quasicategory_singleModuleFamilies
  have hbase : AreNaturallyEquivalent (classifyingPoints k H).hom ((F ≫ Φ) ≫ S.hom) :=
    ((Category.assoc F Φ S.hom).trans ((congrArg (F ≫ ·) hΦp).trans
      (Category.assoc F _ (toAnimated k)).symm)).symm ▸
        (areNaturallyEquivalent_torsorFamily ρ hρ hL hF).symm
  obtain ⟨η₀, hη₀, hηF⟩ := exists_eq_hom_of_areNaturallyEquivalent hS.1 (F ≫ Φ) hbase
  obtain ⟨z, hz⟩ := (hη.2.2 S hS.1 hS).exists_comp_areNaturallyEquivalentOver hS.1
    (Over.homMk η₀ hη₀ : classifyingPoints k H ⟶ S)
  have e : AreNaturallyEquivalent (η.left ≫ z.left) (F ≫ Φ) :=
    (CatTransfer.areNaturallyEquivalent_of_areNaturallyEquivalentOver hz).trans hηF
  obtain ⟨-, -, Ψ, h₁, -⟩ := id hΦ
  have hF' : AreNaturallyEquivalent F ((η.left ≫ z.left) ≫ Ψ) := by
    have h₂ : AreNaturallyEquivalent F ((F ≫ Φ) ≫ Ψ) := by simpa using h₁.comp_left F
    exact h₂.trans (e.symm.comp_right Ψ)
  have ha (γ : J ⥤ TrivialTorsors k H) : (nerveMap γ ≫ η.left) ≫ z.left ≫ Ψ =
      nerveMap γ ≫ (η.left ≫ z.left) ≫ Ψ :=
    (Category.assoc _ _ _).trans (congrArg (nerveMap γ ≫ ·) (Category.assoc _ _ _).symm)
  have h₃ : AreNaturallyEquivalent (nerveMap α ≫ (η.left ≫ z.left) ≫ Ψ)
      (nerveMap β ≫ (η.left ≫ z.left) ≫ Ψ) :=
    ha α ▸ ha β ▸ h.comp_right (z.left ≫ Ψ)
  obtain ⟨K, K₀, K₁, hK⟩ : AreNaturallyEquivalent (nerveMap α ≫ F) (nerveMap β ≫ F) :=
    ((hF'.comp_left (nerveMap α)).trans h₃).trans (hF'.comp_left (nerveMap β)).symm
  -- the components of the equivalence and their matrices
  have hv (γ : J ⥤ TrivialTorsors k H) (j : J) :
      (nerveMap γ ≫ F).app (op ⦋0⦌) (nerveEquiv.symm j) =
        freeVertex (frameObj ι (resolvedObj k (γ.obj j).base)) :=
    (congrArg (F.app _) (show (nerveMap γ).app (op ⦋0⦌) (nerveEquiv.symm j) =
      nerveEquiv.symm (γ.obj j) from ComposableArrows.ext₀ rfl)).trans
        (app_torsor_eq_freeVertex ρ hρ hL hF (γ.obj j))
  have hm (γ : J ⥤ TrivialTorsors k H) {j j' : J} (φ : j ⟶ j') :
      edgeMatrix (((nerve.edgeMk φ).map (nerveMap γ ≫ F)).ofEq (hv γ j) (hv γ j')) =
        torsorMatrix ρ (γ.map φ) :=
    edgeMatrix_torsorFamily ρ hρ hL hF (γ.map φ) _
      (congrArg (F.app _) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  let c (j : J) := MapEdge.component K K₀ K₁ (nerveEquiv.symm j)
  let ε (j : J) := edgeMatrix ((c j).ofEq (hv α j) (hv β j))
  have hε (j : J) : IsIso (ε j) := by
    obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk _
      ((MapEdge.isInvertibleTransformation_iff K K₀ K₁).1 hK (nerveEquiv.symm j))
    exact ⟨edgeMatrix (I.inv.ofEq (hv β j) (hv α j)),
      (edgeMatrix_ofEq_comp (hv α j) (hv β j) (hv α j)
        (Truncated.HomotopyCategory.homMk_comp_homMk I.homInvId.toTruncated)).trans
          (edgeMatrix_ofEq_id _),
      (edgeMatrix_ofEq_comp (hv β j) (hv α j) (hv β j)
        (Truncated.HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated)).trans
          (edgeMatrix_ofEq_id _)⟩
  refine ⟨NatIso.ofComponents (fun j => InducedCategory.isoMk
    (@asIso _ _ ((resolvedMatrices k ι).obj (α.obj j).base) _ (ε j) (hε j))) fun {j j'} φ => ?_⟩
  have sq := homMk_component_square K K₀ K₁ (nerve.edgeMk φ)
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (E := singleModuleFamilies k)
    (homMk (c j).toTruncated ≫ homMk ((nerve.edgeMk φ).map (nerveMap β ≫ F)).toTruncated)
  refine InducedCategory.hom_ext ?_
  show torsorMatrix ρ (α.map φ) ≫ ε j' = ε j ≫ torsorMatrix ρ (β.map φ)
  rw [← hm α φ, ← hm β φ]
  exact (edgeMatrix_ofEq_comp (hv α j) (hv α j') (hv β j') (sq.symm.trans hd.symm)).trans
    (edgeMatrix_ofEq_comp (hv α j) (hv β j) (hv β j') hd.symm).symm

include hρ in
/-- An automorphism that is the identity in one of two equivalent families is the identity in the
other, if the group is a group of matrices. -/
theorem map_eq_id_of_injective (hinj : ∀ R, Function.Injective (ρ R))
    {BG : Over (animatedAlgebras k)} {η : classifyingPoints k H ⟶ BG}
    (hη : IsUniversalMapTo IsDerivedStack η) {J : Type (u + 1)} [Category.{u} J]
    {α β : J ⥤ TrivialTorsors k H}
    (h : AreNaturallyEquivalent (nerveMap α ≫ η.left) (nerveMap β ≫ η.left)) {j : J} {φ : j ⟶ j}
    (hφ : α.map φ = 𝟙 _) : β.map φ = 𝟙 _ := by
  obtain ⟨e⟩ := nonempty_iso_torsorMatrices ρ hρ hη h
  have hα : (α ⋙ torsorMatrices ρ hρ).map φ = 𝟙 _ :=
    (congrArg (torsorMatrices ρ hρ).map hφ).trans ((torsorMatrices ρ hρ).map_id _)
  have hβ : (β ⋙ torsorMatrices ρ hρ).map φ = 𝟙 _ :=
    (cancel_epi (e.hom.app j)).1 ((e.hom.naturality φ).symm.trans
      ((congrArg (· ≫ e.hom.app j) hα).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)))
  let i := zeroClassIso (k := k) (β.obj j).base
  have hb : i.hom ≫ (β.map φ).base ≫ i.inv = 𝟙 _ := congrArg (fun f => f.hom.base) hβ
  have he : (ρ (β.obj j).base (β.map φ).elem : Matrix ι ι (β.obj j).base).map i.inv.hom = 1 :=
    congrArg (fun f => f.hom.entries) hβ
  refine ActedFunctor.QuotientPoint.Hom.ext ?_ (hinj _ (Units.ext ?_))
  · exact (by simpa using congrArg (fun f => i.inv ≫ f ≫ i.hom) hb : (β.map φ).base = 𝟙 _)
  · have h₁ := congrArg (fun M : Matrix ι ι _ => M.map i.hom.hom) he
    rw [Matrix.map_map, Matrix.map_one _ (map_zero _) (map_one _)] at h₁
    refine Eq.trans (Eq.trans ?_ h₁) (congrArg Units.val (map_one (ρ (β.obj j).base))).symm
    exact Matrix.ext fun a b => (ConcreteCategory.congr_hom i.inv_hom_id _).symm

end Frame

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **A classifying stack of an affine algebraic group sees the points of the group**: if two
families of trivial torsors are equivalent in it, an automorphism that is the identity in one is the
identity in the other. -/
theorem map_eq_id_of_areNaturallyEquivalent [Algebra.FiniteType k H]
    {BG : Over (animatedAlgebras k)} {η : classifyingPoints k H ⟶ BG}
    (hη : IsUniversalMapTo IsDerivedStack η) {J : Type (u + 1)} [Category.{u} J]
    {α β : J ⥤ TrivialTorsors k H}
    (h : AreNaturallyEquivalent (nerveMap α ≫ η.left) (nerveMap β ≫ η.left)) {j : J} {φ : j ⟶ j}
    (hφ : α.map φ = 𝟙 _) : β.map φ = 𝟙 _ := by
  classical
  obtain ⟨n, π, hπ⟩ := HopfAlgebra.exists_surjective_bialgHom_coordRing k H
  let e : ∀ R : CommAlgCat.{u} k, Matrix (Fin n) (Fin n) R ≃+* Matrix (ULift.{u} (Fin n))
      (ULift.{u} (Fin n)) R := fun R =>
    (Matrix.reindexAlgEquiv R R Equiv.ulift.symm).toRingEquiv
  let ρ : ∀ R : CommAlgCat.{u} k, (affineGroupFunctor k H).obj R →*
      (Matrix (ULift.{u} (Fin n)) (ULift.{u} (Fin n)) R)ˣ := fun R =>
    ((Module.GeneralLinearBasis.groupPointsEquiv k n R).trans
      (Units.mapEquiv (e R).toMulEquiv)).toMonoidHom.comp (pointsPrecomp π R)
  refine Frame.map_eq_id_of_injective ρ (fun f g => Matrix.ext fun i j => rfl) (fun R => ?_) hη h hφ
  refine ((Module.GeneralLinearBasis.groupPointsEquiv k n R).trans
    (Units.mapEquiv (e R).toMulEquiv)).injective.comp fun g g' hg =>
      Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))
  obtain ⟨b, rfl⟩ := hπ a
  exact congrArg (fun p : HopfAlgebra.Points k _ R => p.1.ofConv b) hg

end DerivedGeometry

end
