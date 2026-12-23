/-
Functors that lift to square-zero thickenings.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Obstruction

/-!
# Functors that lift to square-zero thickenings

A lift of a functor `G` to two square-zero thickenings is a right exact functor between the
thickenings that extends it and commutes with the actions.  It carries a flat presentation of `N`
whose image is flat to a presentation of `G N`; hence the class of any exact sequence with four
terms over the image of that of `N`, as given by an exact model of `G`, is the class of `G N`.

## Main definitions and results

* `CategoryTheory.SquareZeroThickening.Lift`, `Lift.redComparison`
* `Lift.presentation`, `Lift.left_comm`, `Lift.mid_comm`, `Lift.right_comm`
* `Lift.cls_comm`
-/

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Category Limits DerivedCategory

noncomputable section

namespace CategoryTheory.SquareZeroThickening

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {A' : Type u₂} [Category.{v₂} A'] [Abelian A']
  {C : Type u₃} [Category.{v₃} C] [Abelian C] {C' : Type u₄} [Category.{v₄} C'] [Abelian C']

/-- A lift of a functor to two square-zero thickenings. -/
structure Lift (𝔗 : SquareZeroThickening A A') (𝔖 : SquareZeroThickening C C') where
  /-- The functor on the special fibres. -/
  G : A ⥤ C
  /-- The functor on the thickenings. -/
  G' : A' ⥤ C'
  [additive : G'.Additive]
  [preservesFiniteColimits : PreservesFiniteColimits G']
  /-- The lift extends the functor. -/
  incl : 𝔗.i ⋙ G' ≅ G ⋙ 𝔖.i
  /-- The map of twists. -/
  twist' : 𝔗.T' ⋙ G' ⟶ G' ⋙ 𝔖.T'
  epi_twist' : ∀ X, Epi (twist'.app X)
  /-- The map of twists on the special fibres. -/
  twist : 𝔗.T ⋙ G ⟶ G ⋙ 𝔖.T
  map_ε : ∀ X, twist'.app X ≫ 𝔖.ε.app (G'.obj X) = G'.map (𝔗.ε.app X)
  twist_comp : ∀ N, G'.map (𝔗.twistIso.hom.app N) ≫ incl.hom.app (𝔗.T.obj N) ≫
    𝔖.i.map (twist.app N) =
      twist'.app (𝔗.i.obj N) ≫ 𝔖.T'.map (incl.hom.app N) ≫ 𝔖.twistIso.hom.app (G.obj N)

namespace Lift

variable {𝔗 : SquareZeroThickening A A'} {𝔖 : SquareZeroThickening C C'} (L : Lift 𝔗 𝔖)

instance : L.G'.Additive := L.additive

instance : PreservesFiniteColimits L.G' := L.preservesFiniteColimits

theorem map_ε_comp_unit (X : A') :
    L.G'.map (𝔗.ε.app X) ≫ 𝔖.unit.app (L.G'.obj X) = 0 := by
  rw [← L.map_ε, assoc, 𝔖.zero, comp_zero]

/-- The image of a unit is still a cokernel of the image of the action. -/
theorem exact_map (X : A') :
    (ShortComplex.mk (L.G'.map (𝔗.ε.app X)) (L.G'.map (𝔗.unit.app X))
      (by rw [← Functor.map_comp, 𝔗.zero, Functor.map_zero])).Exact :=
  (𝔗.exact X).map_of_epi_of_preservesCokernel L.G' (𝔗.epi_unit X) inferInstance

/-- The reduction of an image, as a map out of the image of the reduction. -/
def redDesc (X : A') : L.G'.obj (𝔗.i.obj (𝔗.red.obj X)) ⟶
    𝔖.i.obj (𝔖.red.obj (L.G'.obj X)) :=
  (L.exact_map X).desc (𝔖.unit.app (L.G'.obj X)) (L.map_ε_comp_unit X)

@[reassoc (attr := simp)]
theorem map_unit_redDesc (X : A') :
    L.G'.map (𝔗.unit.app X) ≫ L.redDesc X = 𝔖.unit.app (L.G'.obj X) :=
  (L.exact_map X).g_desc _ _

/-- Reduction commutes with the lift, as far as a map. -/
def redComparison (X : A') : L.G.obj (𝔗.red.obj X) ⟶ 𝔖.red.obj (L.G'.obj X) :=
  𝔖.i.preimage (L.incl.inv.app (𝔗.red.obj X) ≫ L.redDesc X)

@[reassoc (attr := simp)]
theorem incl_map_redComparison (X : A') :
    L.incl.hom.app (𝔗.red.obj X) ≫ 𝔖.i.map (L.redComparison X) = L.redDesc X := by
  rw [redComparison, Functor.map_preimage, Iso.hom_inv_id_app_assoc]

@[reassoc]
theorem redDesc_naturality {X Y : A'} (φ : X ⟶ Y) :
    L.G'.map (𝔗.i.map (𝔗.red.map φ)) ≫ L.redDesc Y =
      L.redDesc X ≫ 𝔖.i.map (𝔖.red.map (L.G'.map φ)) := by
  have h := 𝔗.unit.naturality φ
  have h' := 𝔖.unit.naturality (L.G'.map φ)
  simp only [Functor.id_map, Functor.comp_map] at h h'
  rw [← cancel_epi (L.G'.map (𝔗.unit.app X)), ← Functor.map_comp_assoc, ← h,
    Functor.map_comp_assoc, map_unit_redDesc]
  exact h'.trans (L.map_unit_redDesc_assoc X _).symm

theorem redComparison_naturality {X Y : A'} (φ : X ⟶ Y) :
    L.G.map (𝔗.red.map φ) ≫ L.redComparison Y =
      L.redComparison X ≫ 𝔖.red.map (L.G'.map φ) := by
  apply 𝔖.i.map_injective
  rw [← cancel_epi (L.incl.hom.app (𝔗.red.obj X)), Functor.map_comp, Functor.map_comp,
    incl_map_redComparison_assoc, ← redDesc_naturality]
  have h := L.incl.hom.naturality (𝔗.red.map φ)
  simp only [Functor.comp_map] at h
  rw [← reassoc_of% h, incl_map_redComparison]

variable {N : A} (P : 𝔗.Presentation N)

instance : Epi (L.G'.map P.π ≫ L.incl.hom.app N) := epi_comp _ _

/-- The presentation of the image. -/
abbrev presentation (hW : 𝔖.IsFlat (L.G'.obj P.W)) : 𝔖.Presentation (L.G.obj N) where
  K := kernel (L.G'.map P.π ≫ L.incl.hom.app N)
  W := L.G'.obj P.W
  ι := kernel.ι _
  π := L.G'.map P.π ≫ L.incl.hom.app N
  zero := kernel.condition _
  shortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
  isFlat := hW

variable (hW : 𝔖.IsFlat (L.G'.obj P.W))

/-- The image of the kernel maps to the kernel. -/
def kernelMap : L.G'.obj P.K ⟶ (L.presentation P hW).K :=
  kernel.lift _ (L.G'.map P.ι)
    (by rw [← Functor.map_comp_assoc, P.zero, Functor.map_zero, zero_comp])

theorem kernelMap_ι : L.kernelMap P hW ≫ (L.presentation P hW).ι = L.G'.map P.ι :=
  kernel.lift_ι _ _ _

/-- The reduced image maps to the reduced kernel. -/
def redKernelMap : L.G.obj (𝔗.red.obj P.K) ⟶ 𝔖.red.obj (L.presentation P hW).K :=
  L.redComparison P.K ≫ 𝔖.red.map (L.kernelMap P hW)

theorem left_comm :
    L.G.map P.left ≫ L.redKernelMap P hW = L.twist.app N ≫ (L.presentation P hW).left := by
  have hact : L.G'.map P.actK ≫ L.kernelMap P hW =
      L.twist'.app P.W ≫ (L.presentation P hW).actK := by
    rw [← cancel_mono (L.presentation P hW).ι, assoc, kernelMap_ι, ← Functor.map_comp, P.actK_ι,
      ← L.map_ε]
    exact (congrArg (L.twist'.app P.W ≫ ·) (L.presentation P hW).actK_ι.symm).trans
      (assoc _ _ _).symm
  have hu := 𝔖.unit.naturality (L.kernelMap P hW)
  simp only [Functor.id_map, Functor.comp_map] at hu
  have : Epi (L.G'.map (𝔗.T'.map P.π) ≫ L.G'.map (𝔗.twistIso.hom.app N) ≫
      L.incl.hom.app (𝔗.T.obj N)) := epi_comp _ _
  apply 𝔖.i.map_injective
  rw [← cancel_epi (L.G'.map (𝔗.T'.map P.π) ≫ L.G'.map (𝔗.twistIso.hom.app N) ≫
      L.incl.hom.app (𝔗.T.obj N))]
  have hi := L.incl.hom.naturality P.left
  have ht := L.twist'.naturality P.π
  simp only [Functor.comp_map] at hi ht
  simp only [Functor.map_comp, assoc, redKernelMap, ← reassoc_of% hi,
    incl_map_redComparison_assoc, reassoc_of% (L.twist_comp N), Presentation.map_left,
    Iso.hom_inv_id_app_assoc]
  have hl : 𝔗.T'.map P.π ≫ 𝔗.twistIso.hom.app N ≫ 𝔗.twistIso.inv.app N ≫ P.left' =
      P.actK ≫ 𝔗.unit.app P.K :=
    (congrArg (𝔗.T'.map P.π ≫ ·) (Iso.hom_inv_id_app_assoc 𝔗.twistIso N _)).trans P.map_π_left'
  simp only [← Functor.map_comp_assoc]
  rw [hl, Functor.map_comp_assoc, map_unit_redDesc_assoc, ← hu, reassoc_of% hact, reassoc_of% ht]
  refine congrArg (L.twist'.app P.W ≫ ·) ((L.presentation P hW).map_π_left'.symm.trans ?_)
  rw [← Functor.map_comp_assoc]

theorem mid_comm :
    L.G.map P.mid ≫ L.redComparison P.W =
      L.redKernelMap P hW ≫ (L.presentation P hW).mid := by
  rw [redKernelMap, assoc, ← Functor.map_comp, kernelMap_ι]
  exact L.redComparison_naturality P.ι

theorem right_comm :
    L.G.map P.right = L.redComparison P.W ≫ (L.presentation P hW).right := by
  apply 𝔖.i.map_injective
  have hi := L.incl.hom.naturality P.right
  simp only [Functor.comp_map] at hi
  rw [← cancel_epi (L.G'.map (𝔗.unit.app P.W) ≫ L.incl.hom.app (𝔗.red.obj P.W)), assoc, assoc,
    ← hi, Functor.map_comp, incl_map_redComparison_assoc, ← Functor.map_comp_assoc,
    P.unit_map_right]
  exact ((L.presentation P hW).unit_map_right).symm.trans (L.map_unit_redDesc_assoc P.W _).symm

end Lift

section Derived

variable [HasDerivedCategory.{w} C] {C'' : Type u₄} [Category.{v₄} C''] [Abelian C'']
  {𝔗 : SquareZeroThickening A A'} {𝔖 : SquareZeroThickening (CochainComplex C ℤ) C''}
  (L : Lift 𝔗 𝔖) {N : A} (P : 𝔗.Presentation N) (𝔠 : 𝔖.Cover)
  {Y X : CochainComplex C ℤ}

/-- **The class over the image of a presentation is the class of the image.** -/
theorem Lift.cls_comm (hW : 𝔖.IsFlat (L.G'.obj P.W)) (S : CochainComplex.FourTerm Y X)
    (y : Y ⟶ L.G.obj (𝔗.T.obj N)) (a : S.G ⟶ L.G.obj (𝔗.red.obj P.K))
    (b : S.F ⟶ L.G.obj (𝔗.red.obj P.W)) (x : X ⟶ L.G.obj N)
    (hf : S.f ≫ a = y ≫ L.G.map P.left) (hm : S.mid ≫ b = a ≫ L.G.map P.mid)
    (hg : S.g ≫ x = b ≫ L.G.map P.right) :
    S.cls ≫ (Q.map (y ≫ L.twist.app N))⟦(2 : ℤ)⟧' =
      Q.map x ≫ 𝔠.classNatTrans.app (L.G.obj N) := by
  rw [𝔠.classNatTrans_app_eq (L.presentation P hW)]
  refine CochainComplex.FourTerm.cls_naturality S (L.presentation P hW).fourTerm _
    (a ≫ L.redKernelMap P hW) (b ≫ L.redComparison P.W) x ?_ ?_ ?_
  · exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans ((assoc _ _ _).trans
      ((congrArg (y ≫ ·) (L.left_comm P hW)).trans (assoc _ _ _).symm)))
  · simp only [Presentation.fourTerm, CochainComplex.FourTerm.mid_ofExact]
    exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) hm).trans ((assoc _ _ _).trans
      ((congrArg (a ≫ ·) (L.mid_comm P hW)).trans (assoc _ _ _).symm)))
  · exact hg.trans ((congrArg (b ≫ ·) (L.right_comm P hW)).trans (assoc _ _ _).symm)

end Derived

end CategoryTheory.SquareZeroThickening

end
