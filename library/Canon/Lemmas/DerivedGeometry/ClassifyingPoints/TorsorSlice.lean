import Canon.DerivedGeometry.ClassifyingStack
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Translation
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceInitial
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.InfinityCat.LocalAlongLifts
import Canon.Lemmas.InfinityCat.RelativeCylinderLift

/-!
# The arrows out of the trivial torsor

Let `η` be a map from the points of the classifying prestack of `G = Spec H` to a left fibration
`S` over animated algebras, and `v` the image of the trivial torsor over the ground ring.  A point
of `G` over `R` gives an arrow from `v` to the image of the trivial torsor over `R`, so the nerve
of the translation category maps to the arrows out of `v`.  When the discrete ground ring is
initial among animated algebras, these arrows form a model of the point: a derived stack.

## Main definitions and results

* `DerivedGeometry.torsorVertex`: the image of the trivial torsor over the ground ring.
* `DerivedGeometry.torsorSlice`: the map from the translation category, with
  `torsorSlice_sliceEnd`.
* `DerivedGeometry.isDerivedStack_slice_torsorVertex`: the arrows out of the trivial torsor.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace InfinityCat.LeftLocalization

variable {C : SSet.{u}}

/-- The arrows out of a strongly initial vertex map to their ends by a trivial fibration. -/
theorem rlp_sliceEnd_of_isStronglyInitial {s : C _⦋0⦌} (hs : IsStronglyInitial s) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sliceEnd s) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {top bot} sq => ?_⟩
  let pt : C ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from C
  have hs' : IsInitialOver pt s := fun n σ τ _ hσ =>
    (hs n σ hσ).imp fun _ h => ⟨h, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let G : (∂Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ C := (β_ _ _).hom ≫ (Δ[1] ◁ top) ≫ sliceEval s
  have hι₀ : ∀ Z : SSet.{u}, (ι₀ : Z ⟶ Z ⊗ Δ[1]) ≫ (β_ Z Δ[1]).hom = endIncl 0 Z :=
    fun Z => CartesianMonoidalCategory.hom_ext _ _ (by simp [endIncl]) (by simp [endIncl])
  have hι₁ : ∀ Z : SSet.{u}, (ι₁ : Z ⟶ Z ⊗ Δ[1]) ≫ (β_ Z Δ[1]).hom = endIncl 1 Z :=
    fun Z => CartesianMonoidalCategory.hom_ext _ _ (by simp [endIncl]) (by simp [endIncl])
  have hend : ∀ {X Y : SSet.{u}} (f : X ⟶ Y) (i : Fin 2),
      endIncl i X ≫ (Δ[1] ◁ f) = f ≫ endIncl i Y := fun f i => by
    apply CartesianMonoidalCategory.hom_ext <;> simp [endIncl]
  obtain ⟨F, hFA, hF₀, hF₁, -⟩ := IsInitialOver.exists_cylinder_lift (π := pt) ∂Δ[m] G
    (g₀ := SSet.const s) (g₁ := bot)
    (by rw [reassoc_of% (hι₀ _), reassoc_of% (hend top 0), endIncl_zero_sliceEval, comp_const,
      comp_const])
    (by rw [reassoc_of% (hι₁ _), reassoc_of% (hend top 1), endIncl_one_sliceEval, sq.w])
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun k c _ => by rwa [const_app_vertex]
  let F' : Δ[1] ⊗ Δ[m] ⟶ C := (β_ _ _).hom ≫ F
  have hF'₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F' = SSet.const s := by
    change endIncl 0 _ ≫ F' = _
    rw [← hι₀, Category.assoc, SymmetricCategory.symmetry_assoc, hF₀]
  refine ⟨⟨⟨sliceLift F' hF'₀, slice_hom_ext ?_, ?_⟩⟩⟩
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_sliceLift_sliceEval]
    change (Δ[1] ◁ _) ≫ (β_ _ _).hom ≫ F = _
    rw [BraidedCategory.braiding_naturality_right_assoc, hFA]
    exact SymmetricCategory.symmetry_assoc _ _ _
  · rw [← endIncl_one_sliceEval, ← Category.assoc, ← hend, Category.assoc,
      whiskerLeft_sliceLift_sliceEval, ← hι₁, Category.assoc, SymmetricCategory.symmetry_assoc,
      hF₁]

/-- A left fibration that is a trivial fibration over the base is local along every monomorphism. -/
theorem restricts_of_rlp {K K' V : Over C} (g : K ⟶ K') [Mono g.left]
    (hV : (MorphismProperty.monomorphisms SSet.{u}).rlp V.hom) : Restricts g V := by
  intro A B a ha
  have : Mono a := ha
  refine hasLiftingProperty_restr g V a fun f f' hf hf' hff' => ?_
  have : Mono (K'.left ◁ a) := ⟨fun u v h => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using h =≫ fst _ _) ((cancel_mono a).1 (by simpa using h =≫ snd _ _))⟩
  have : Mono (g.left ▷ B) := ⟨fun u v h => CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono g.left).1 (by simpa using h =≫ fst _ _)) (by simpa using h =≫ snd _ _)⟩
  let L : (K'.left ⊗ B : SSet.{u}).Subcomplex := Subcomplex.range (K'.left ◁ a)
  let R : (K'.left ⊗ B : SSet.{u}).Subcomplex := Subcomplex.range (g.left ▷ B)
  obtain ⟨F, hFL, hFR⟩ := exists_glue L R (L ⊔ R) le_rfl
    (inv (Subcomplex.toRange (K'.left ◁ a)) ≫ f) (inv (Subcomplex.toRange (g.left ▷ B)) ≫ f')
    (fun d x hL hR => by
      obtain ⟨⟨y, p⟩, rfl⟩ := hL
      obtain ⟨⟨x, q⟩, hx⟩ := hR
      have h₁ : g.left.app d x = y := congrArg Prod.fst hx
      have h₂ : q = a.app d p := congrArg Prod.snd hx
      subst h₁ h₂
      refine (congrArg (f.app d) (congrArg (fun φ => φ.app d (g.left.app d x, p))
        (IsIso.hom_inv_id (Subcomplex.toRange (K'.left ◁ a))))).trans ?_
      refine (congrArg (fun φ => φ.app d (x, p)) hff').trans ?_
      exact (congrArg (f'.app d) (congrArg (fun φ => φ.app d (x, a.app d p))
        (IsIso.hom_inv_id (Subcomplex.toRange (g.left ▷ B))))).symm)
  have hFa : Subcomplex.toRange (K'.left ◁ a) ≫ Subcomplex.homOfLE (le_sup_left : L ≤ L ⊔ R) ≫ F =
      f := by
    ext d x
    exact (hFL d _ _ ⟨x, rfl⟩).trans (congrArg (fun φ => f.app d (φ.app d x))
      (IsIso.hom_inv_id (Subcomplex.toRange (K'.left ◁ a))))
  have hFg : Subcomplex.toRange (g.left ▷ B) ≫ Subcomplex.homOfLE (le_sup_right : R ≤ L ⊔ R) ≫ F =
      f' := by
    ext d x
    exact (hFR d _ _ ⟨x, rfl⟩).trans (congrArg (fun φ => f'.app d (φ.app d x))
      (IsIso.hom_inv_id (Subcomplex.toRange (g.left ▷ B))))
  have := hV (L ⊔ R).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq F (L ⊔ R).ι V.hom (fst _ _ ≫ K'.hom) := ⟨by
    ext d ⟨x, hx⟩
    rcases hx with hx | hx
    · obtain ⟨y, rfl⟩ := hx
      refine (congrArg (fun φ => V.hom.app d (φ.app d y)) hFa).trans ?_
      exact congrArg (fun φ => φ.app d y) (hf.trans (whiskerLeft_fst_assoc _ _ _).symm)
    · obtain ⟨y, rfl⟩ := hx
      refine (congrArg (fun φ => V.hom.app d (φ.app d y)) hFg).trans ?_
      exact congrArg (fun φ => φ.app d y)
        (hf'.trans ((whiskerRight_fst_assoc _ _ _).trans
          (congrArg (fst _ _ ≫ ·) (Over.w g))).symm)⟩
  refine ⟨sq.lift, sq.fac_right, ?_, ?_⟩
  · rw [show K'.left ◁ a = Subcomplex.toRange (K'.left ◁ a) ≫
      Subcomplex.homOfLE (le_sup_left : L ≤ L ⊔ R) ≫ (L ⊔ R).ι from rfl, Category.assoc,
      Category.assoc, sq.fac_left, hFa]
  · rw [show g.left ▷ B = Subcomplex.toRange (g.left ▷ B) ≫
      Subcomplex.homOfLE (le_sup_right : R ≤ L ⊔ R) ≫ (L ⊔ R).ι from rfl, Category.assoc,
      Category.assoc, sq.fac_left, hFg]

end InfinityCat.LeftLocalization

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H] {S : Over (animatedAlgebras k)}
  (η : classifyingPoints k H ⟶ S)

/-- The image of the trivial torsor over the ground ring. -/
abbrev torsorVertex : S.left _⦋0⦌ :=
  η.left.app _ (trivialTorsor k H)

/-- The identity point is carried to every point. -/
def Translation.originArrow :
    (Functor.const (Translation k H)).obj
        (Translation.torsor (CommAlgCat.of k k) : TrivialTorsors k H) ⟶
      Translation.forgetPoint k H where
  app b := ⟨CommAlgCat.ofHom (Algebra.ofId k b.base), Translation.groupPoint b, rfl⟩
  naturality a b f := by
    refine ActedFunctor.QuotientPoint.Hom.ext
      (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _)) ?_
    change Translation.groupPoint b * (affineGroupFunctor k H).map _ 1 =
      f.elem * (affineGroupFunctor k H).map f.base (Translation.groupPoint a)
    rw [map_one, mul_one, Translation.act_groupPoint]

/-- The family of arrows out of the trivial torsor of the points of `G`. -/
def torsorSlice : nerve (Translation k H) ⟶ slice (torsorVertex H η) :=
  sliceLift ((β_ _ _).hom ≫ nerveHomotopy (Translation.originArrow H) ≫ η.left) (by
    have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (β_ Δ[1] (nerve (Translation k H))).hom = ι₀ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    refine ((Category.assoc _ _ _).symm.trans (e =≫ _)).trans ?_
    refine ((ι₀_nerveHomotopy_assoc (Translation.originArrow H) η.left)).trans ?_
    rw [← SSet.const_comp]
    congr 1)

/-- The arrows of the points of `G` end at the trivial torsors. -/
theorem torsorSlice_sliceEnd :
    torsorSlice H η ≫ sliceEnd (torsorVertex H η) =
      nerveMap (Translation.forgetPoint k H) ≫ η.left := by
  have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (β_ Δ[1] (nerve (Translation k H))).hom = ι₁ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have h : torsorSlice H η ≫ endIncl 1 _ =
      endIncl 1 (nerve (Translation k H)) ≫ (Δ[1] ◁ torsorSlice H η) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [endIncl]
  rw [← endIncl_one_sliceEval, reassoc_of% h, torsorSlice, whiskerLeft_sliceLift_sliceEval]
  change lift _ _ ≫ _ = _
  exact (((Category.assoc _ _ _).symm.trans (e =≫ _))).trans
    (ι₁_nerveHomotopy_assoc (Translation.originArrow H) η.left)

/-- The arrows out of the trivial torsor lie over animated algebras by a trivial fibration, when
the discrete ground ring is strongly initial. -/
theorem rlp_slice_torsorVertex (hS : leftFibrations S.hom)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (sliceEnd (torsorVertex H η) ≫ S.hom) := by
  have := animatedAlgebras.quasicategory k
  have hv : S.hom.app _ (torsorVertex H η) = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) (trivialTorsor k H)).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  rw [← sliceMap_sliceEnd]
  exact MorphismProperty.comp_mem _ _ _ (rlp_sliceMap hS _)
    (rlp_sliceEnd_of_isStronglyInitial (hv.symm ▸ hk))

/-- **The arrows out of the trivial torsor form the point**: a derived stack, when the discrete
ground ring is strongly initial. -/
theorem isDerivedStack_slice_torsorVertex (hS : leftFibrations S.hom)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))) :
    IsDerivedStack (Over.mk (sliceEnd (torsorVertex H η) ≫ S.hom)) := by
  have := animatedAlgebras.quasicategory k
  have hrlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Over.mk (sliceEnd (torsorVertex H η) ≫ S.hom)).hom := rlp_slice_torsorVertex H η hS hk
  have hlf : leftFibrations (sliceEnd (torsorVertex H η) ≫ S.hom) := by
    have := hS.innerFibration
    have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd _) hS
  refine (isDerivedStack_iff hlf).2 fun c => isLocalAlong_of_restricts hlf ?_
  exact restricts_of_rlp c.inclusion hrlp

end DerivedGeometry
