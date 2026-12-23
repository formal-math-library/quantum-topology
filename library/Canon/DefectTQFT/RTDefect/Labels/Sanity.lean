import Canon.DefectTQFT.RTDefect.Labels
import Canon.Lemmas.SharedLemmasB.MatrixWalls
import Canon.Lemmas.DefectTQFT.MatrixFrobenius
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.FoldedProduct
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedPair
import Canon.Lemmas.DefectTQFT.RTDefect.SplitSemisimple
import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.FurtherTheory.RTDefect.BimoduleLines
import Canon.Lemmas.FurtherTheory.RTDefect.CliffordAlgebra
import Canon.Lemmas.FurtherTheory.RTDefect.CubicPair
import Canon.Lemmas.FurtherTheory.RTDefect.EqualWalls
import Canon.Lemmas.FurtherTheory.RTDefect.FusedWalls
import Canon.Lemmas.FurtherTheory.RTDefect.GradedOpposite
import Canon.Lemmas.FurtherTheory.RTDefect.LineCircle
import Canon.Lemmas.FurtherTheory.RTDefect.OrientedWalls
import Canon.Lemmas.FurtherTheory.RTDefect.ReflectAlgebra
import Canon.Lemmas.FurtherTheory.RTDefect.RegionLines
import Canon.Lemmas.FurtherTheory.RTDefect.RegionRibbon
import Canon.Lemmas.FurtherTheory.RTDefect.ShiftedLine
import Canon.Lemmas.FurtherTheory.RTDefect.TransparentLine
import Canon.Lemmas.RefinedNotions.RTDefect.CrossedFactors
import Canon.Lemmas.FurtherNotions.RTDefect.ObjectCopies
import Canon.Lemmas.FurtherNotions.RTDefect.SourceLines
import Canon.PrTensor.Central
import Canon.Lemmas.TensorCat.SVec

/-!
# Tests for the labels of theories with surface defects

Inside one region the lines are cyclic multimodules over the Δ-separable symmetric Frobenius
algebras of its category (`lines_of_region`, `lines_of_algebras`), without walls the objects of
trivial twist (`exists_line_without_walls_iff`), at a single wall the modules over its algebra
(`lines_of_one_algebra`).  The examples are the matrices over a field (`exists_matrix_wall`), the
group algebra of the lines graded by `ℤ/3` over the field with seven elements and walls between two
different regions.
-/

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open CategoryTheory MonoidalCategory TensorCat MonObj FurtherTheory.RTDefect

section Source

attribute [local instance] regionPivotal

/-- The walls from the region `r` to itself act on lines as the algebras `A` of its category, among
which every Δ-separable symmetric Frobenius algebra occurs. -/
def AreWallAlgebras {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
    [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
    {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
    (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)) (r : ι)
    [RightRigidCategory (C r)] [PivotalCategoryB (C r)]
    (A : WallAmong P {r} → SymmetricFrobeniusAlgebra (C r)) : Prop :=
  (∀ w h, Nonempty ((⟨(w.algebra E h).obj⟩ : Mon (regionProduct E {r}).carrier) ≅
    (regionFunctor E {r} (Finset.mem_singleton_self r)).mapMon.obj ⟨(A w).obj⟩)) ∧
  ∀ B : SymmetricFrobeniusAlgebra (C r), ∃ w, Nonempty ((⟨(A w).obj⟩ : Mon (C r)) ≅ ⟨B.obj⟩)

/-- **Inside one region the labels are the source's.**  An object of its category labels a line at
given signed walls exactly if it is that of a cyclic multimodule over the signed algebras. -/
theorem lines_of_region {k : Type v} [Field k] {ι : Type (v + 1)}
    {B : ι → LinearRibbonCat.{v + 1, v} k} [∀ i, Limits.HasFiniteBiproducts (B i).Obj]
    {P : ∀ i j, FoldedProduct k (B i).twist (B j).twist}
    (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => (B (f a)).twist) (r : ι) :
    letI := twistPivotal (B r).twist (B r).isRibbon.1
    ∃ A : WallAmong P {r} → SymmetricFrobeniusAlgebra (B r).Obj, AreWallAlgebras E r A ∧
      ∀ {n : ℕ} (list : Fin n → WallAmong P {r} × ℤˣ) (X : (B r).Obj),
        LabelsLine (P := P) E X (fun i => ((list i).1.1, (list i).2)) ↔
          ∃ M : CyclicMultimodule (B r) (fun w => ⟨(A w).obj⟩) list, Nonempty (X ≅ M.obj) :=
  exists_wallAlgebras (C := fun i => (B i).Obj) (θ := fun i => (B i).twist) (P := P) (E := E)
    (fun i => (B i).isRibbon) r

/-- The source's surface labels are the walls `A ⊠ 1` of the Δ-separable symmetric Frobenius
algebras `A` of one category.  The lines at a list of these with signs are the source's: the cyclic
multimodules over the list of algebras, if different members of the list have different walls. -/
theorem lines_of_algebras {k : Type v} [Field k] {ι : Type (v + 1)}
    {B : ι → LinearRibbonCat.{v + 1, v} k} [∀ i, Limits.HasFiniteBiproducts (B i).Obj]
    {P : ∀ i j, FoldedProduct k (B i).twist (B j).twist}
    (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => (B (f a)).twist) (r : ι) :
    letI := twistPivotal (B r).twist (B r).isRibbon.1
    let wall (A : SymmetricFrobeniusAlgebra (B r).Obj) : WallLabel P :=
      ⟨r, r, surfaceLeft P (B r).isRibbon (B r).isRibbon A.obj A.isDeltaSeparableSymmetric⟩
    ∀ {n : ℕ} (list : Fin n → SymmetricFrobeniusAlgebra (B r).Obj × ℤˣ)
      (_ : ∀ i j, wall (list i).1 = wall (list j).1 → (list i).1 = (list j).1) (X : (B r).Obj),
      LabelsLine E X (fun i => (wall (list i).1, (list i).2)) ↔
        ∃ M : CyclicMultimodule (B r) (fun A => ⟨A.obj⟩) list, Nonempty (X ≅ M.obj) :=
  FurtherNotions.RTDefect.labelsLine_algebras_iff (C := fun i => (B i).Obj) (θ := fun i => (B i).twist)
    P E (fun i => (B i).isRibbon) r

/-- **The lines at a single wall** with the algebra `A` are the modules over `A`. -/
theorem lines_of_one_algebra {k : Type v} [Field k] {ι : Type (v + 1)}
    {B : ι → LinearRibbonCat.{v + 1, v} k} [∀ i, Limits.HasFiniteBiproducts (B i).Obj]
    {P : ∀ i j, FoldedProduct k (B i).twist (B j).twist}
    (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => (B (f a)).twist) (r : ι) :
    letI := twistPivotal (B r).twist (B r).isRibbon.1
    ∀ (A : SymmetricFrobeniusAlgebra (B r).Obj) (X : (B r).Obj),
      LabelsLine E X ![(⟨r, r, surfaceLeft P (B r).isRibbon (B r).isRibbon A.obj
        A.isDeltaSeparableSymmetric⟩, 1)] ↔ Nonempty (ModObj A.obj X) := by
  let _ := twistPivotal (B r).twist (B r).isRibbon.1
  intro A X
  have h := (FurtherNotions.RTDefect.labelsLine_algebras_iff (C := fun i => (B i).Obj)
    (θ := fun i => (B i).twist) P E (fun i => (B i).isRibbon) r ![(A, 1)]
    (fun i j _ => by rw [Subsingleton.elim i j]) X).trans
    (SharedLemmasB.MatrixWalls.exists_multimodule_iff (B := B r) (alg := fun A => ⟨A.obj⟩) A X)
  have e : (fun i => (FurtherNotions.RTDefect.algebraWall P (fun i => (B i).isRibbon) r
      (![(A, (1 : ℤˣ))] i).1, (![(A, (1 : ℤˣ))] i).2)) =
      ![(FurtherNotions.RTDefect.algebraWall P (fun i => (B i).isRibbon) r A, 1)] :=
    funext fun i => by
      obtain rfl := Subsingleton.elim i 0
      rfl
  rwa [e] at h

/-- The finite-dimensional vector spaces with the flip as braiding and the trivial twist. -/
abbrev vectorSpaces (K : Type) [Field K] : LinearRibbonCat.{1, 0} K where
  Obj := FGModuleCat K
  twist := Iso.refl _
  isRibbon := isRibbon_refl_of_symmetric

/-- **Vector spaces as the only region.**  At a wall whose algebra consists of the `n × n` matrices
the lines are the vector spaces whose dimension is a multiple of `n`. -/
theorem exists_matrix_wall {K : Type} [Field K] {n : ℕ} (hn : (n : K) ≠ 0) :
    ∃ (P : ∀ _ _ : PUnit.{2}, FoldedProduct K (vectorSpaces K).twist (vectorSpaces K).twist)
      (E : ∀ {m : ℕ} (_ : Fin m → PUnit.{2}),
        RegionProduct K fun _ : Fin m => (vectorSpaces K).twist)
      (w : WallLabel (C := fun _ => (vectorSpaces K).Obj) P),
      w.surface.obj = (P _ _).pairing.obj (FGModuleCat.of K (Matrix (Fin n) (Fin n) K), 𝟙_ _) ∧
        ∀ X : (vectorSpaces K).Obj,
          LabelsLine E (r := PUnit.unit) X ![(w, 1)] ↔ n ∣ Module.finrank K X := by
  have : Limits.HasFiniteBiproducts (FGModuleCat.{0} K) := .of_hasFiniteProducts
  have hV := IsSplitSemisimple.fgModuleCat K
  let _ := SharedLemmasB.SurfaceAlgebras.pivotal K
  let A : SurfaceAlgebra K := ⟨Matrix (Fin n) (Fin n) K, MatrixModel.matrixFrobenius K n hn,
    MatrixModel.mul_matrixFrobenius_copairing K n hn⟩
  let D := SharedLemmasB.SurfaceAlgebras.toCategory A
  let P (_ _ : PUnit.{2}) : FoldedProduct K (vectorSpaces K).twist (vectorSpaces K).twist :=
    constructedFoldedProduct (vectorSpaces K).isRibbon.1 (vectorSpaces K).isRibbon.1 hV hV
  let E {m : ℕ} (_ : Fin m → PUnit.{2}) : RegionProduct K fun _ : Fin m => (vectorSpaces K).twist :=
    constructedRegionProduct (fun _ => (vectorSpaces K).isRibbon.1) fun _ => hV
  refine ⟨P, E, ⟨PUnit.unit, PUnit.unit, surfaceLeft P (i := PUnit.unit) (j := PUnit.unit)
    (vectorSpaces K).isRibbon (vectorSpaces K).isRibbon D.obj D.isDeltaSeparableSymmetric⟩, rfl,
    fun X => ?_⟩
  exact (lines_of_one_algebra (B := fun _ : PUnit.{2} => vectorSpaces K) E PUnit.unit D X).trans
    ((SharedLemmasB.MatrixWalls.nonempty_modObj_iff A X).trans
      (SharedLemmasB.MatrixWalls.nonempty_algHom_matrix_iff (fun h => hn (by simp [h])) X))

end Source

section General

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

attribute [local instance] regionPivotal

/-- An object of a region is the object of a line if its image in the product is. -/
theorem hasObject_iff (x : LineLabel P E) {r : ι} (X : C r) :
    HasObject x X ↔
      ∃ hr : r ∈ loopRegions x.region, Nonempty ((regionFunctor E _ hr).obj X ≅ x.obj) :=
  Iff.rfl

/-- It labels a line at given signed walls if it is the object of one with these walls. -/
theorem labelsLine_iff {r : ι} (X : C r) {n : ℕ} (list : Fin n → WallLabel P × ℤˣ) :
    LabelsLine E X list ↔ ∃ (x : LineLabel P E) (hn : x.size = n),
      HasObject x X ∧ ∀ i, ((x.wall i).1, x.sign i) = list (i.cast hn) :=
  Iff.rfl

/-- Inside one region with finite direct sums the object of a line is an object of its category,
unique up to isomorphism. -/
theorem exists_hasObject [∀ i, Limits.HasFiniteBiproducts (C i)] (x : LineLabel P E) (r : ι)
    (hr : ∀ a, x.region a = r) :
    ∃ X : C r, HasObject x X ∧ ∀ Y : C r, HasObject x Y ↔ Nonempty (X ≅ Y) := by
  obtain ⟨n, h, list, M, rfl⟩ := exists_eq_regionLine x r hr
  have hS := insideRegions_eq r n
  have hm := mem_insideRegions r n
  have hb := bijective_regionFunctor_map (E := E) hS hm
  have : (regionFunctor E (insideRegions r n) hm).Full := ⟨fun f => (hb _ _).2 f⟩
  have : (regionFunctor E (insideRegions r n) hm).Faithful := ⟨fun h => (hb _ _).1 h⟩
  obtain ⟨X, ⟨e⟩⟩ := exists_regionFunctor_iso (E := E) hS hm M.obj
  refine ⟨X, ⟨hm, ⟨e⟩⟩, fun Y => ⟨fun ⟨_, ⟨f⟩⟩ => ?_, fun ⟨f⟩ => ?_⟩⟩
  · exact ⟨(regionFunctor E _ hm).preimageIso (e ≪≫ f.symm)⟩
  · exact ⟨hm, ⟨(regionFunctor E _ hm).mapIso f.symm ≪≫ e⟩⟩

/-- **Lines without walls** are the objects of trivial twist. -/
theorem exists_line_without_walls_iff [∀ i, RightRigidCategory (C i)] (h : ∀ i, IsRibbon (θ i))
    (r : ι) (X : C r) :
    (∃ x : LineLabel P E, x.size = 0 ∧ HasObject x X) ↔ (θ r).hom.app X = 𝟙 X :=
  ⟨fun ⟨x, hn, hX⟩ => twist_of_line_without_walls x hn hX, fun hX =>
    ⟨bulkLine P E r X (isRibbon_regionProduct _ fun _ => h _) hX, rfl, mem_insideRegions r 0,
      ⟨Iso.refl _⟩⟩⟩

/-- **Lines at `n` equal walls** of equal signs have the objects whose twist has an `n`-th root. -/
theorem exists_line_at_equal_walls_iff [∀ i, RightRigidCategory (C i)] (h : ∀ i, IsRibbon (θ i))
    (r : ι) {n : ℕ} (hn : n ≠ 0) (X : C r) :
    (∃ x : LineLabel P E, x.size = n ∧ HasObject x X ∧
      ∀ i j, (x.wall i).1 = (x.wall j).1 ∧ x.sign i = x.sign j) ↔
    ∃ g : Aut X, (g ^ n).hom = (θ r).hom.app X :=
  ⟨fun ⟨x, hx, hX, hw⟩ => hx ▸ exists_root_of_equal_walls x (hx ▸ hn) hw hX,
    fun ⟨g, hg⟩ => exists_line_of_root h r n X g hg⟩

/-- The algebra of a wall of a line or its opposite, as the sign of the wall says. -/
abbrev wallAlgebra (x : LineLabel P E) (i : Fin x.size) :
    Mon (regionProduct E (loopRegions x.region)).carrier :=
  signedAlgebra (regionRibbon E _ x.isRibbon) (fun w => ⟨(w.algebra E x.isRibbon).obj⟩)
    (x.wall i, x.sign i)

/-- Walls without cyclic symmetry need no further structure: the labels are the modules over the
tensor product of the signed algebras. -/
theorem existsUnique_toMod (x : LineLabel P E) (hn : x.size ≠ 0)
    (hx : ∀ p, 0 < p → p < x.size →
      ∃ i, (x.wall ((finRotate _ ^ p) i), x.sign ((finRotate _ ^ p) i)) ≠ (x.wall i, x.sign i))
    (N : CategoryTheory.Mod _ (tensorAlgebra (wallAlgebra x)).X) :
    ∃! M : WallMultimodule _ x.isRibbon fun i => (x.wall i, x.sign i), M.toMod = N :=
  (CyclicMultimodule.bijective_toMod (list := fun i => (x.wall i, x.sign i)) hn hx).existsUnique N

/-- **Lines between two walls are bimodules.**  The labels of the lines at which two walls between
the same regions meet correspond to the bimodules over the algebras of these walls. -/
theorem exists_bimod_bijection {i j : ι} (A D : SurfaceLabel (P i j))
    (h : IsRibbon (regionProduct E (loopRegions ![i, j, i])).twist) :
    ∃ φ : WallBimod A D h → {x : LineLabel P E // ∃ hn : x.size = 2,
        ∀ a, ((x.wall a).1, x.sign a) = parallelWalls A D (a.cast hn)},
      φ.Bijective ∧ ∀ X, HEq (φ X).1.obj X.X :=
  ⟨fun X => ⟨bimodLine A D h X, rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩,
    ⟨fun _ _ hXY => bimodLine_injective A D h (congrArg Subtype.val hXY), fun ⟨x, hn, hw⟩ =>
      (exists_eq_bimodLine A D h x hn hw).imp fun _ hX => Subtype.ext hX.symm⟩,
    fun X => heq_of_eq (obj_bimodLine A D h X)⟩

/-- Between two different regions they are the bimodules in `C ⊠ D^rev`. -/
theorem exists_line_iff_exists_bimod {i j : ι} (hij : i ≠ j) (A D : SurfaceLabel (P i j))
    (h : IsRibbon (regionProduct E (loopRegions ![i, j, i])).twist) (X : (P i j).carrier) :
    (∃ (x : LineLabel P E) (hn : x.size = 2) (hi : i ∈ loopRegions x.region)
      (hj : j ∈ loopRegions x.region),
      (∀ a, ((x.wall a).1, x.sign a) = parallelWalls A D (a.cast hn)) ∧
        Nonempty ((wallFunctor P E _ hi hj).obj X ≅ x.obj)) ↔
      ∃ M : Bimod ⟨A.obj⟩ ⟨D.obj⟩, Nonempty (X ≅ M.X) :=
  FurtherTheory.RTDefect.exists_line_iff_exists_bimod A D h hij X

/-- **Inside one region a surface is folded through the Drinfeld centre**: its label acts on lines
as its image under the functor `C ⊠ C^rev → Z(C) → C`. -/
theorem exists_wallFunctor_iso_pairFunctor (S : Finset ι) {r : ι} (hr : r ∈ S) :
    ∃ e : (P r r).pairing ⋙ wallFunctor P E S hr hr ≅
        (Published3.DrinfeldCenter.pairFunctor (C r) ⋙ DrinfeldCenter.forget (C r)) ⋙
          regionFunctor E S hr,
      NatTrans.IsMonoidal e.hom := by
  have := isMonoidal_wallFunctorIso P E S hr hr
  obtain ⟨c, hc⟩ := RefinedNotions.exists_pairFunctor_forget_iso (C r)
  obtain ⟨t, ht⟩ := RefinedNotions.exists_foldedTensor_comp_iso (regionFunctor E S hr)
  exact ⟨wallFunctorIso P E S hr hr ≪≫ t ≪≫
    (Functor.isoWhiskerRight c.symm (regionFunctor E S hr) :),
    inferInstanceAs (NatTrans.IsMonoidal (_ ≫ _ ≫ Functor.whiskerRight c.inv _))⟩

/-- By the braiding `X ⊠ Y ↦ X ⊗ Y` becomes `X ⊠ Y ↦ Y ⊗ X`, where the two factors cross by the
braiding and not by its inverse. -/
theorem exists_wallFunctor_iso_swap (S : Finset ι) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    letI := monoidalSwap (regionProduct E S).carrier (regionProduct E S).carrier
    ∃ e : (P i j).pairing ⋙ wallFunctor P E S hi hj ≅
        (regionFunctor E S hi).prod (regionFunctor E S hj) ⋙
          CategoryTheory.Prod.swap _ _ ⋙ tensor _,
      NatTrans.IsMonoidal e.hom := by
  let _ := monoidalSwap (regionProduct E S).carrier (regionProduct E S).carrier
  have := isMonoidal_wallFunctorIso P E S hi hj
  obtain ⟨t, ht⟩ := RefinedNotions.exists_foldedTensor_iso_swap (regionFunctor E S hi)
    (regionFunctor E S hj)
  exact ⟨wallFunctorIso P E S hi hj ≪≫ t, inferInstanceAs (NatTrans.IsMonoidal (_ ≫ _))⟩

/-- If they might cross by the braiding in `X ⊗ Y` as well, they would centralise each other. -/
theorem centralize_of_wallFunctor_iso_tensor (S : Finset ι) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (e : (P i j).pairing ⋙ wallFunctor P E S hi hj ≅
      (regionFunctor E S hi).prod (regionFunctor E S hj) ⋙ tensor _) [NatTrans.IsMonoidal e.hom]
    (X : C i) (Y : C j) :
    Centralize ((regionFunctor E S hi).obj X) ((regionFunctor E S hj).obj Y) := by
  have := isMonoidal_wallFunctorIso P E S hi hj
  have : NatTrans.IsMonoidal (e.symm ≪≫ wallFunctorIso P E S hi hj).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (e.inv ≫ _))
  exact RefinedNotions.centralize_of_tensor_iso _ _ (e.symm ≪≫ wallFunctorIso P E S hi hj) X Y

/-- So the algebra `A ⊠ B` of a wall acts on lines as the tensor product of the images of `B` and
`A`, in this order. -/
theorem exists_iso_pair (S : Finset ι) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (A : Mon (C i))
    (B : Mon (C j)) :
    ∃ φ : (wallFunctor P E S hi hj).mapMon.obj ((P i j).pairing.mapMon.obj (pairMon A B)) ≅
        (regionFunctor E S hj).mapMon.obj B ⊗ (regionFunctor E S hi).mapMon.obj A,
      φ.hom.hom = (wallFunctorIso P E S hi hj).hom.app (A.X, B.X) ≫ (β_ _ _).hom :=
  ⟨pairMonIso (regionFunctor E S hi) (regionFunctor E S hj) (P i j) _ (wallFunctorIso P E S hi hj)
    (isMonoidal_wallFunctorIso P E S hi hj) A B, Category.id_comp _⟩

/-- **Walls fuse.**  So inside one region a wall with the algebra `A ⊠ B` has the lines of two walls
with the algebras `1 ⊠ B` and `A ⊠ 1`, which a loop around the line crosses in this order. -/
theorem labelsLine_pair_iff [∀ i, RightRigidCategory (C i)] (h : ∀ i, IsRibbon (θ i)) (r : ι)
    (A B : C r) [FrobeniusObj A] [FrobeniusObj B]
    (hA : letI := twistPivotal (θ r) (h r).1; IsDeltaSeparableSymmetric A)
    (hB : letI := twistPivotal (θ r) (h r).1; IsDeltaSeparableSymmetric B)
    (hne : surfaceLeft P (h r) (h r) A hA ≠ surfaceRight P (h r) (h r) B hB) (X : C r) :
    LabelsLine E X ![(⟨r, r, surfacePair P (h r) (h r) A B hA hB⟩, 1)] ↔
      LabelsLine E X ![(⟨r, r, surfaceRight P (h r) (h r) B hB⟩, 1),
        (⟨r, r, surfaceLeft P (h r) (h r) A hA⟩, 1)] :=
  FurtherTheory.RTDefect.labelsLine_pair_iff h r A B hA hB hne X

/-- The free module `A ⊗ X` labels a line at a wall with the algebra `A`, for every object `X`. -/
theorem labelsLine_free [∀ i, RightRigidCategory (C i)] (h : ∀ i, IsRibbon (θ i)) (r : ι)
    (A : C r) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ r) (h r).1; IsDeltaSeparableSymmetric A) (X : C r) :
    LabelsLine E (A ⊗ X) ![(⟨r, r, surfaceLeft P (h r) (h r) A hA⟩, 1)] :=
  FurtherTheory.RTDefect.labelsLine_free h r A hA X

/-- The functor that carries objects `X` and `Y` of the regions on the two sides of a wall to their
tensor product `X ⊗ Y` in the product of the regions, by the inverse of the braiding. -/
abbrev tensorOfSides {S : Finset ι} (w : WallAmong P S) :
    C w.1.source × C w.1.target ⥤ (regionProduct E S).carrier :=
  (regionFunctor E S w.2.1).prod (regionFunctor E S w.2.2) ⋙ RefinedNotions.foldedTensor _

/-- The functor of a wall is no further choice: every other linear monoidal functor that carries
`X ⊠ Y` to `X ⊗ Y` gives the same algebra. -/
theorem nonempty_algebra_iso {S : Finset ι} (w : WallAmong P S)
    (h : IsRibbon (regionProduct E S).twist)
    (F : (P w.1.source w.1.target).carrier ⥤ (regionProduct E S).carrier)
    [F.Monoidal] [F.Additive] [F.Linear k]
    (e : (P _ _).pairing ⋙ F ≅ tensorOfSides w) [NatTrans.IsMonoidal e.hom] :
    Nonempty (F.mapMon.obj ⟨w.1.surface.obj⟩ ≅ ⟨(w.algebra E h).obj⟩) := by
  have := isMonoidal_wallFunctorIso P E S w.2.1 w.2.2
  obtain ⟨φ, _, -⟩ := FurtherTheory.RTDefect.exists_unique_extension_iso (P _ _).isDeligneProduct e
    (wallFunctorIso P E S w.2.1 w.2.2)
  exact ⟨(Functor.mapMonNatIso φ).app _⟩

/-- The order of the regions around a line is no further choice: their product in any other order is
equivalent, with the functors of the regions and the twist. -/
theorem exists_regionProduct_equivalence (x : LineLabel P E) {n : ℕ} {f : Fin n → ι}
    (hf : f.Injective) (hx : Set.range f = Set.range x.region) :
    ∃ (F : (regionProduct E (loopRegions x.region)).carrier ⥤ (E f).carrier) (_ : F.Braided)
      (_ : F.Additive) (_ : F.Linear k), F.IsEquivalence ∧
        (∀ {i} (hi : i ∈ loopRegions x.region) {a} (ha : f a = i),
          Nonempty (regionFunctor E _ hi ⋙ F ≅ factorFunctor @E f a ha)) ∧
        PreservesTwist F (regionProduct E _).twist (E f).twist := by
  classical
  exact exists_braidedEquivalence_regionProduct E hf (hx.trans (by simp))

/-- **Between two different regions** the functor of the walls is an equivalence, so the lines there
lie in `C ⊠ D^rev`. -/
theorem isEquivalence_wallFunctor (w : WallLabel P) (hw : w.source ≠ w.target) {S : Finset ι}
    (hS : ∀ a, a ∈ S ↔ a = w.source ∨ a = w.target) :
    (wallFunctor P E S ((hS _).2 (.inl rfl)) ((hS _).2 (.inr rfl))).IsEquivalence :=
  FurtherTheory.RTDefect.isEquivalence_wallFunctor P E hw hS

/-- A positive wall of a line acts from the left, a negative one from the right. -/
theorem act_mul (x : LineLabel P E) (i : Fin x.size) :
    let A := ((x.wall i).algebra E x.isRibbon).obj
    let M := x.obj
    let l : A ⊗ M ⟶ M := x.act i
    let r : M ⊗ A ⟶ M := (β_ A M).inv ≫ l
    (x.sign i = 1 → μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) ∧
      (x.sign i = -1 → M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) := by
  let B := regionRibbon E _ x.isRibbon
  let alg : WallAmong P _ → Mon B.Obj := fun w => ⟨(w.algebra E x.isRibbon).obj⟩
  let A : Mon B.Obj := alg (x.wall i)
  have key : ∀ (s : ℤˣ) (m : ModObj (signedAlgebra B alg (x.wall i, s)).X x.obj)
      (h : A.X ⊗ x.obj = (signedAlgebra B alg (x.wall i, s)).X ⊗ x.obj),
      (s = 1 → IsAction A (eqToHom h ≫ m.smul)) ∧
        (s = -1 → IsAction (Mon.braidedOpposite A) (eqToHom h ≫ m.smul)) := by
    refine fun s m h => ⟨?_, ?_⟩
    · rintro rfl
      exact (congrArg (IsAction A) (Category.id_comp m.smul)).mpr ⟨m.one_smul, m.mul_smul⟩
    · rintro rfl
      exact (congrArg (IsAction (Mon.braidedOpposite A)) (Category.id_comp m.smul)).mpr
        ⟨m.one_smul, m.mul_smul⟩
  refine ⟨fun h => ((key _ (x.multimodule.act i rfl) _).1 h).2, fun h => ?_⟩
  exact ((isAction_braidedOpposite_iff A _).1 ((congrArg (IsAction (Mon.braidedOpposite A))
    (Iso.hom_inv_id_assoc (β_ A.X x.obj) (x.act i))).mpr
      ((key _ (x.multimodule.act i rfl) _).2 h))).2

/-- At a single wall there is the same region on both sides. -/
theorem source_eq_target_of_size (x : LineLabel P E) (h : x.size = 1) (i : Fin x.size) :
    (x.wall i).1.source = (x.wall i).1.target := by
  obtain ⟨n, region, h0, wall, sign, hs, ht, hE, M⟩ := x
  obtain rfl : n = 1 := h
  obtain rfl := Subsingleton.elim i 0
  refine (hs 0).trans (Eq.trans ?_ (ht 0).symm)
  split
  · exact h0.symm
  · exact h0

/-- Every loop of regions with signs carries a line. -/
theorem exists_lineLabel [∀ i, RightRigidCategory (C i)] (h : ∀ i, IsRibbon (θ i)) {n : ℕ}
    (r : Fin (n + 1) → ι) (h0 : r (Fin.last n) = r 0) (s : Fin n → ℤˣ) :
    ∃ x : LineLabel P E, x.size = n ∧ HEq x.region r ∧ HEq x.sign s :=
  ⟨transparentLine P E r h0 s (isRibbon_regionProduct _ fun _ => h _), rfl, HEq.rfl, HEq.rfl⟩

/-- Next to walls whose signs have no symmetry every object of the region labels a line. -/
theorem exists_lineLabel_obj [∀ i, RightRigidCategory (C i)] (h : ∀ i, IsRibbon (θ i)) (r : ι)
    {n : ℕ} (hn : n ≠ 0) (s : Fin n → ℤˣ)
    (hs : ∀ p, 0 < p → p < n → ∃ i, s ((finRotate n ^ p) i) ≠ s i) (X : C r) :
    ∃ x : LineLabel P E, x.size = n ∧ HEq x.sign s ∧ HasObject x X := by
  have hE : IsRibbon (regionProduct E (insideRegions r n)).twist :=
    isRibbon_regionProduct _ fun _ => h _
  let B := regionRibbon E _ hE
  let alg : WallAmong P _ → Mon B.Obj := fun w => ⟨(w.algebra E hE).obj⟩
  let M : B.Obj := (regionFunctor E _ (mem_insideRegions r n)).obj X
  have hu : ∀ i a, unitList P r s i = a → IsIso η[(signedAlgebra B alg a).X] := fun i a hi =>
    hi ▸ isIso_one_transparent P E hE _ _ _
  let act : ∀ i {a}, unitList P r s i = a → ModObj (signedAlgebra B alg a).X M := fun i a hi =>
    have := hu i a hi
    unitMod (B := B) (signedAlgebra B alg a).X M
  exact ⟨regionLine hE _ (.ofActions hn
    (fun p h0 h1 => (hs p h0 h1).imp fun i hi e => hi (congrArg Prod.snd e)) M act fun i j _ =>
      have := hu j _ rfl
      braidCommute_of_isIso_one (act i rfl).smul (act j rfl).one_smul), rfl, HEq.rfl,
    mem_insideRegions r n, ⟨Iso.refl _⟩⟩

/-- Any wall may come first: every line has a label that starts at its second wall. -/
theorem exists_line_from_second_wall (x : LineLabel P E) :
    ∃ (y : LineLabel P E) (hn : y.size = x.size), HEq y.obj x.obj ∧
      ∀ i, (y.wall i).1 = (x.wall (finRotate x.size (i.cast hn))).1 ∧
        y.sign i = x.sign (finRotate x.size (i.cast hn)) :=
  exists_shifted x

/-- The walls and regions of a line fit together around it: its circle is a decorated sphere. -/
theorem isDefectSphere_circle {Q : Type (v + 1)}
    (f : Q → ℤˣ → StratifiedComplex.Class (rtLabels P E Q) 1) (x : LineLabel P E) :
    StratifiedComplex.IsDefectSphere (rtAdjacency P E f) (i := 1)
      (circleSphere (L := rtLabels P E Q) (fun a => ((x.wall a).1, x.sign a))
        fun j => x.region (Fin.ofNat _ (j + 1))) :=
  isDefectSphere_lineCircle P E f x

end General

section Recovery

open MonObj ComonObj
open scoped CategoryTheory.Obj

attribute [local instance] FrobeniusObj.instTensorUnit Functor.obj.instComonObj FrobeniusObj.map

/-- Walls exist only between semisimple braided categories with duals and a twist. -/
theorem regions_of_walls {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
    [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
    {P : ∀ i j, FoldedProduct k (θ i) (θ j)} (x : WallLabel P) :
    ∀ i, i = x.source ∨ i = x.target →
      IsTwist (θ i) ∧ Nonempty (RightRigidCategory (C i)) ∧ IsSplitSemisimple k (C i) :=
  fun i _ =>
    ⟨(P i i).isTwist_left, (P i i).nonempty_rightRigidCategory_left, (P i i).isSplitSemisimple_left⟩

/-- A Δ-separable symmetric algebra of the first region labels a wall to any second region,
through its pairing with the unit; so with a single category every algebra of it labels a wall. -/
theorem exists_wallLabel_of_algebra {k : Type v} [Field k] {ι : Type (v + 1)}
    {C : ι → Type (v + 1)} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
    [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
    [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
    (P : ∀ i j, FoldedProduct k (θ i) (θ j)) (i j : ι) (hθ : IsRibbon (θ i))
    (hθ' : IsRibbon (θ j)) (A : C i) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ i) hθ.1; IsDeltaSeparableSymmetric A) :
    ∃ x : WallLabel P, x.source = i ∧ x.target = j ∧
      HEq x.surface.obj ((P i j).pairing.obj (A, 𝟙_ (C j))) :=
  ⟨⟨i, j, surfaceLeft P hθ hθ' A hA⟩, rfl, rfl, HEq.rfl⟩

/-- Folding: so does an algebra of the second region, which enters with the reversed braiding and
the inverse twist. -/
theorem exists_wallLabel_of_algebra_folded {k : Type v} [Field k] {ι : Type (v + 1)}
    {C : ι → Type (v + 1)} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
    [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
    [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
    (P : ∀ i j, FoldedProduct k (θ i) (θ j)) (i j : ι) (hθ : IsRibbon (θ i))
    (hθ' : IsRibbon (θ j)) (B : C j) [FrobeniusObj B]
    (hB : letI := twistPivotal (θ j) hθ'.1; IsDeltaSeparableSymmetric B) :
    ∃ x : WallLabel P, x.source = i ∧ x.target = j ∧
      HEq x.surface.obj ((P i j).pairing.obj (𝟙_ (C i), B)) :=
  ⟨⟨i, j, surfaceRight P hθ hθ' B hB⟩, rfl, rfl, HEq.rfl⟩

open DefectTQFT.RTDefect.GradedAlgebra in
/-- So the group algebra of the lines graded by `ℤ/3` labels a wall from their category to
itself; it is not commutative. -/
theorem exists_wallLabel_groupAlgebra :
    ∃ x : WallLabel (C := fun _ : PUnit.{2} => Graded) (θ := fun _ => gradedTwist)
        (fun _ _ => gradedProduct),
      x.surface.obj = gradedProduct.pairing.obj (all, 𝟙_ Graded) ∧
        (β_ x.surface.obj x.surface.obj).hom ≫ μ[x.surface.obj] ≠ μ[x.surface.obj] :=
  ⟨⟨PUnit.unit, PUnit.unit, surface⟩, rfl, braiding_mul_surface_ne⟩

/-- A Frobenius algebra in a folded product whose comultiplication is no section of its product
labels no wall. -/
theorem not_exists_wallLabel_of_comul_mul_ne {k : Type v} [Field k] {ι : Type (v + 1)}
    {C : ι → Type (v + 1)} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
    [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
    {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (P : ∀ i j, FoldedProduct k (θ i) (θ j)) {i j : ι}
    (X : (P i j).carrier) [F : FrobeniusObj X] (hF : Δ[X] ≫ μ[X] ≠ 𝟙 X) :
    ¬ ∃ x : WallLabel P, (⟨x.source, x.target, x.surface.obj, x.surface.frobenius⟩ :
      Σ a b, Σ X : (P a b).carrier, FrobeniusObj X) = ⟨i, j, X, F⟩ := by
  rintro ⟨⟨a, b, A⟩, h⟩
  cases h
  let _ := (P a b).pivotal
  exact hF A.isDeltaSeparableSymmetric.comul_mul

/-- The unit with the comultiplication multiplied and the counit divided by a scalar. -/
@[instance_reducible]
private def scaledUnit {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (P : FoldedProduct k θ θ) (a : kˣ) : FrobeniusObj (𝟙_ P.carrier) where
  comul := (a : k) • (λ_ (𝟙_ P.carrier)).inv
  counit := (↑a⁻¹ : k) • 𝟙 _
  counit_comul := by simp [smul_smul]
  comul_counit := by simp [smul_smul, unitors_inv_equal]
  comul_assoc := by simp [smul_smul, unitors_inv_equal]
  mul_comul := by simp [mul_def]; monoidal
  mul_comul' := by simp [mul_def]; monoidal

open DefectTQFT.RTDefect.GradedAlgebra in
/-- **Symmetry alone is not enough.**  Some symmetric Frobenius algebra in the folded product of two
copies of the graded lines labels no wall: the unit with its comultiplication doubled. -/
theorem exists_symmetric_no_wallLabel :
    ∃ (X : gradedProduct.carrier) (F : FrobeniusObj X),
      gradedProduct.twist.hom.app X ▷ X ≫ (β_ X X).hom ≫ μ[X] ≫ ε[X] = μ[X] ≫ ε[X] ∧
      ¬ ∃ x : WallLabel (C := fun _ : PUnit.{2} => Graded) (θ := fun _ => gradedTwist)
          (fun _ _ => gradedProduct),
        (⟨x.surface.obj, x.surface.frobenius⟩ : Σ X : gradedProduct.carrier, FrobeniusObj X) =
          ⟨X, F⟩ := by
  let F := scaledUnit gradedProduct (Units.mk0 2 (by decide))
  refine ⟨_, F, ?_, fun ⟨⟨_, _, A⟩, hx⟩ => ?_⟩
  · simpa [gradedProduct.isTwist.app_unit] using congrArg (· ≫ ε) unitors_equal.symm
  have key (Z : Σ X : gradedProduct.carrier, FrobeniusObj X) (hZ : ⟨A.obj, A.frobenius⟩ = Z) :
      letI := Z.2; Δ[Z.1] ≫ μ[Z.1] = 𝟙 Z.1 := by
    subst hZ
    let _ := gradedProduct.pivotal
    exact A.isDeltaSeparableSymmetric.comul_mul
  have h' : (2 : ZMod 7) • 𝟙 (𝟙_ gradedProduct.carrier) = 𝟙 _ := by
    refine Eq.trans ?_ (key _ hx)
    change _ = ((2 : ZMod 7) • (λ_ (𝟙_ gradedProduct.carrier)).inv) ≫ (λ_ _).hom
    rw [Linear.smul_comp, Iso.inv_hom_id]
  have h0 : 𝟙 (𝟙_ gradedProduct.carrier) = 0 := by
    have : ((2 : ZMod 7) - 1) • 𝟙 (𝟙_ gradedProduct.carrier) = 0 := by
      rw [sub_smul, one_smul, h', sub_self]
    exact (smul_eq_zero.1 this).resolve_left (by decide)
  exact image_one_counit_ne_zero ((Category.id_comp _).symm.trans
    ((congrArg (· ≫ _) h0).trans Limits.zero_comp))

end Recovery

section Symmetric

open ComonObj
open scoped CategoryTheory.Obj

open FurtherNotions.RTDefect

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj PrTensor.sectLMonoidal
attribute [local instance] cliffordFrobenius

/-- **The walls between two regions** are the Frobenius algebras `A` in their folded product whose
comultiplication is a section of the product and whose pairing is symmetric for the twist. -/
theorem nonempty_walls_equiv {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
    [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
    (P : ∀ i j, FoldedProduct k (θ i) (θ j)) (i j : ι) :
    Nonempty ({x : WallLabel P // x.source = i ∧ x.target = j} ≃
      {A : Σ X : (P i j).carrier, FrobeniusObj X // letI := A.2; Δ[A.1] ≫ μ[A.1] = 𝟙 A.1 ∧
        (P i j).twist.hom.app A.1 ▷ A.1 ≫ (β_ A.1 A.1).hom ≫ μ[A.1] ≫ ε[A.1] =
          μ[A.1] ≫ ε[A.1]}) :=
  ⟨{ toFun := fun
      | ⟨⟨_, _, A⟩, rfl, rfl⟩ => ⟨⟨A.obj, A.frobenius⟩,
        (isDeltaSeparableSymmetric_iff_pairing (P _ _).isTwist _).1 A.isDeltaSeparableSymmetric⟩
     invFun := fun A => letI := A.1.2; ⟨⟨i, j, { obj := A.1.1, isDeltaSeparableSymmetric :=
        (isDeltaSeparableSymmetric_iff_pairing (P _ _).isTwist _).2 A.2 }⟩, rfl, rfl⟩
     left_inv := by rintro ⟨⟨_, _, A⟩, rfl, rfl⟩; rfl
     right_inv := fun _ => rfl }⟩

/-- An algebra `A` of the first region is Δ-separable symmetric exactly if `A ⊠ 𝟙` is. -/
theorem isDeltaSeparableSymmetric_left_iff {k : Type v} [Field k] {C D : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D} (P : FoldedProduct k θ θ')
    (h : 𝟙 (𝟙_ D) ≠ 0) (A : C) [FrobeniusObj A] :
    let T : C × RevBraided D ⥤ P.carrier := P.pairing
    letI : T.Monoidal := P.pairingMonoidal
    let F : C ⥤ P.carrier := Prod.sectL C (𝟙_ (RevBraided D)) ⋙ T
    (letI := P.pivotal; IsDeltaSeparableSymmetric (F.obj A)) ↔
      letI := twistPivotal θ P.isTwist_left
      IsDeltaSeparableSymmetric A := by
  have hT : IsDeligneProduct k P.pairing := P.isDeligneProduct
  have : (left P).Faithful := hT.faithful_prod'_const_comp (𝟭 C) (𝟙_ D) h
  exact isDeltaSeparableSymmetric_image_iff P.isTwist_left P.isTwist (left P) (left_map_twist P) A

/-- **Only symmetric algebras label walls.**  A Frobenius algebra `A` of the first region labels a
wall, as `A ⊠ 𝟙`, exactly if it is Δ-separable symmetric there. -/
theorem exists_wallLabel_left_iff {k : Type v} [Field k] {ι : Type (v + 1)}
    {C : ι → Type (v + 1)} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
    [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
    [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
    (P : ∀ i j, FoldedProduct k (θ i) (θ j)) (i j : ι) (h : 𝟙 (𝟙_ (C j)) ≠ 0) (A : C i)
    [FrobeniusObj A] :
    let T : C i × RevBraided (C j) ⥤ (P i j).carrier := (P i j).pairing
    letI : T.Monoidal := (P i j).pairingMonoidal
    let F : C i ⥤ (P i j).carrier := Prod.sectL (C i) (𝟙_ (RevBraided (C j))) ⋙ T
    (∃ x : WallLabel P, (⟨x.source, x.target, x.surface.obj, x.surface.frobenius⟩ :
        Σ a b, Σ X : (P a b).carrier, FrobeniusObj X) = ⟨i, j, F.obj A, FrobeniusObj.map F A⟩) ↔
      letI := twistPivotal (θ i) (P i j).isTwist_left
      IsDeltaSeparableSymmetric A := by
  intro T F
  let _ : T.Monoidal := (P i j).pairingMonoidal
  refine .trans ⟨fun ⟨⟨a, b, B⟩, h⟩ => ?_, fun h =>
    ⟨⟨i, j, { obj := F.obj A, isDeltaSeparableSymmetric := h }⟩, rfl⟩⟩
    (isDeltaSeparableSymmetric_left_iff (P i j) h A)
  have key (Z : Σ X : (P i j).carrier, FrobeniusObj X)
      (h : (⟨a, b, B.obj, B.frobenius⟩ : Σ a b, Σ X : (P a b).carrier, FrobeniusObj X) =
        ⟨i, j, Z⟩) : letI := (P i j).pivotal; letI := Z.2; IsDeltaSeparableSymmetric Z.1 := by
    cases h
    exact B.isDeltaSeparableSymmetric
  exact key ⟨_, _⟩ h

/-- The folded product of two copies of super vector spaces with the trivial twist. -/
abbrev superProduct : FoldedProduct ℂ (Iso.refl (𝟭 SVec.1)) (Iso.refl (𝟭 SVec.1)) :=
  constructedFoldedProduct isRibbon_refl_of_symmetric.1 isRibbon_refl_of_symmetric.1
    (.of_isFusion SVec.isFusion) (.of_isFusion SVec.isFusion)

/-- **Δ-separability alone is not enough.**  Some Δ-separable Frobenius algebra labels no wall: the
Clifford algebra of super vector spaces is not symmetric for the trivial twist. -/
theorem exists_deltaSeparable_no_wallLabel :
    ∃ (X : superProduct.carrier) (F : FrobeniusObj X), Δ[X] ≫ μ[X] = 𝟙 X ∧
      ¬ ∃ x : WallLabel (C := fun _ : PUnit.{2} => SVec.1) (θ := fun _ => Iso.refl _)
          fun _ _ => superProduct,
        (⟨x.surface.obj, x.surface.frobenius⟩ : Σ X : superProduct.carrier, FrobeniusObj X) =
          ⟨X, F⟩ := by
  let T : SVec.1 × RevBraided SVec.1 ⥤ superProduct.carrier := superProduct.pairing
  let _ : T.Monoidal := superProduct.pairingMonoidal
  let F : SVec.1 ⥤ superProduct.carrier := Prod.sectL SVec.1 (𝟙_ (RevBraided SVec.1)) ⋙ T
  refine ⟨F.obj clifford, FrobeniusObj.map F clifford, ?_, fun ⟨⟨_, _, A⟩, hx⟩ =>
    not_isDeltaSeparableSymmetric_clifford
      ((isDeltaSeparableSymmetric_left_iff superProduct (id_nonzero _) clifford).1 ?_)⟩
  · simp only [Functor.obj.Δ_def, Functor.obj.μ_def, Category.assoc, Functor.Monoidal.δ_μ_assoc,
      ← F.map_comp, clifford_comul_mul, F.map_id]
  · have key (Z : Σ X : superProduct.carrier, FrobeniusObj X) (hZ : ⟨A.obj, A.frobenius⟩ = Z) :
        letI := superProduct.pivotal; letI := Z.2; IsDeltaSeparableSymmetric Z.1 := by
      subst hZ
      exact A.isDeltaSeparableSymmetric
    exact key _ hx

end Symmetric

section Graded

open DefectTQFT.RTDefect.GradedAlgebra

attribute [local instance] DefectTQFT.RTDefect.GradedAlgebra.frobenius regionPivotal

/-- The lines graded by `ℤ/3` as the only region. -/
abbrev GradedRegion (_ : PUnit.{2}) : Type 1 :=
  Graded

/-- The walls from this region to itself. -/
abbrev gradedWalls (_ _ : PUnit.{2}) : FoldedProduct (ZMod 7) gradedTwist gradedTwist :=
  gradedProduct

/-- The labels of lines in this region. -/
abbrev GradedLine : Type 1 :=
  LineLabel (C := GradedRegion) (θ := fun _ => gradedTwist) gradedWalls gradedRegions

/-- The product of the regions in `S` is a ribbon category. -/
theorem isRibbon_graded (S : Finset PUnit.{2}) : IsRibbon (regionProduct (k := ZMod 7)
    (C := GradedRegion) (θ := fun _ => gradedTwist) gradedRegions S).twist :=
  isRibbon_regionProduct _ fun _ => VecG.isRibbon_twist _

/-- At the wall `i` of a line stands the group algebra, and the object of the line is the algebra of
this wall with its multiplication from the left. -/
def IsRegularAt (x : GradedLine) (i : Fin x.size) : Prop :=
  let A := ((x.wall i).algebra (fun {n} => gradedRegions (n := n)) x.isRibbon).obj
  (x.wall i).1.surface = surface ∧ ∃ e : x.obj ≅ A, x.act i ≫ e.hom = A ◁ e.hom ≫ μ[A]

/-- The group algebra on itself labels a line at a positive wall. -/
theorem exists_isRegularAt_pos :
    ∃ (x : GradedLine) (i : Fin x.size), x.sign i = 1 ∧ IsRegularAt x i := by
  have h := isRibbon_graded (insideRegions PUnit.unit 1)
  let w : WallAmong (C := GradedRegion) gradedWalls (insideRegions PUnit.unit 1) :=
    ⟨⟨PUnit.unit, PUnit.unit, surface⟩, mem_insideRegions _ _, mem_insideRegions _ _⟩
  let A := (w.algebra (fun {n} => gradedRegions (n := n)) h).obj
  have hA : (𝟙 (A ⊗ A) ≫ μ[A]) ≫ 𝟙 A = A ◁ 𝟙 A ≫ μ[A] := by simp
  exact ⟨regionLine (C := GradedRegion) h ![(w, 1)] (.regular _), (0 : Fin 1), rfl, rfl,
    Iso.refl A, hA⟩

/-- The group algebra at a wall differs from its opposite. -/
theorem braiding_mul_wall_ne {S : Finset PUnit.{2}} (hS : S = {PUnit.unit})
    (w : WallAmong (C := GradedRegion) gradedWalls S) (hw : w.1.surface = surface)
    (h : IsRibbon _) :
    let A := (w.algebra (fun {n} => gradedRegions (n := n)) h).obj
    (β_ A A).hom ≫ μ[A] ≠ μ[A] := by
  obtain ⟨⟨_, _, A⟩, hi, hj⟩ := w
  obtain rfl : A = surface := hw
  let E {n : ℕ} (f : Fin n → PUnit.{2}) := gradedRegions f
  have hb := bijective_regionFunctor_map (k := ZMod 7) (C := GradedRegion)
    (θ := fun _ => gradedTwist) (E := E) hS hi (all ⊗ all) all
  exact braiding_mul_ne _ (regionFunctor (k := ZMod 7) (C := GradedRegion)
    (θ := fun _ => gradedTwist) E S hj) hb.1 _ (wallFunctorIso (C := GradedRegion)
      (θ := fun _ => gradedTwist) gradedWalls E S hi hj) (isMonoidal_wallFunctorIso _ _ _ _ _)

/-- It labels no line at a negative wall, at which the opposite algebra acts. -/
theorem not_isRegularAt_neg (x : GradedLine) (i : Fin x.size) (h : x.sign i = -1) :
    ¬ IsRegularAt x i := by
  rintro ⟨hs, e, he⟩
  exact braiding_mul_wall_ne (Finset.eq_singleton_iff_unique_mem.2
    ⟨(x.wall i).2.1, fun _ _ => rfl⟩) _ hs x.isRibbon
      (braiding_mul_of_rightAction e he ((act_mul x i).2 h))

/-- The square of the group algebra labels a line at two equal walls. -/
theorem exists_square_line :
    ∃ (x : GradedLine) (i : Fin x.size), x.size = 2 ∧
      (∀ j, (x.wall j).1.surface = surface ∧ x.sign j = 1) ∧
      Nonempty (x.obj ≅ ((x.wall i).algebra (fun {n} => gradedRegions (n := n)) x.isRibbon).obj ⊗
        ((x.wall i).algebra (fun {n} => gradedRegions (n := n)) x.isRibbon).obj) := by
  have h := isRibbon_graded (insideRegions PUnit.unit 2)
  exact ⟨regionLine (C := GradedRegion) h
    (fun _ : Fin 2 => (⟨⟨PUnit.unit, PUnit.unit, surface⟩, mem_insideRegions _ _,
      mem_insideRegions _ _⟩, 1)) (.square _), (0 : Fin 2), rfl,
    fun _ => ⟨rfl, rfl⟩, ⟨Iso.refl _⟩⟩

end Graded

section Oriented

open DefectTQFT.RTDefect.GradedAlgebra

attribute [local instance] DefectTQFT.RTDefect.GradedAlgebra.frobenius pairRightRigid

/-- The twist of the algebra of a wall between the cubic and the trivial region satisfies
`(θ - 1) (θ - 2) = 0` and is not the identity. -/
abbrev HasCubicValues (x : WallLabel CubicPair.folded) : Prop :=
  ((CubicPair.folded x.source x.target).twist.hom.app x.surface.obj - 𝟙 _) ≫
      ((CubicPair.folded x.source x.target).twist.hom.app x.surface.obj - (2 : ZMod 7) • 𝟙 _) = 0 ∧
    (CubicPair.folded x.source x.target).twist.hom.app x.surface.obj ≠ 𝟙 _

/-- Between two different regions the order matters: a wall from the cubic to the trivial region
has such an algebra. -/
theorem exists_wall_cubic_to_trivial :
    ∃ x : WallLabel CubicPair.folded,
      x.source = ⟨true⟩ ∧ x.target = ⟨false⟩ ∧ HasCubicValues x := by
  obtain ⟨x, hs, ht, hA⟩ := exists_wallLabel_of_algebra CubicPair.folded ⟨true⟩ ⟨false⟩
    (VecG.isRibbon_twist _) (VecG.isRibbon_twist _)
    (all : CubicPair.Category ⟨true⟩)
    ((isDeltaSeparableSymmetric_iff (VecG.isRibbon_twist _) _).2 ⟨comul_mul, pairing_symm⟩)
  obtain ⟨s, t, A⟩ := x
  subst hs ht
  refine ⟨⟨_, _, A⟩, rfl, rfl, ?_⟩
  have key : ∀ Z, Z = CubicPair.pairedAll →
      ((CubicPair.folded ⟨true⟩ ⟨false⟩).twist.hom.app Z - 𝟙 _) ≫
          ((CubicPair.folded ⟨true⟩ ⟨false⟩).twist.hom.app Z - (2 : ZMod 7) • 𝟙 _) = 0 ∧
        (CubicPair.folded ⟨true⟩ ⟨false⟩).twist.hom.app Z ≠ 𝟙 _ := by
    rintro _ rfl
    exact CubicPair.twist_pairedAll
  exact key A.obj (eq_of_heq hA)

/-- Only the identity satisfies both quadratic relations. -/
private theorem eq_id_of_two_quadratics {D : Type 1} [Category.{0} D] [Preadditive D]
    [Linear (ZMod 7) D] {Z : D} (φ : Z ⟶ Z)
    (h2 : (φ - 𝟙 Z) ≫ (φ - (2 : ZMod 7) • 𝟙 Z) = 0)
    (h4 : (φ - 𝟙 Z) ≫ (φ - (4 : ZMod 7) • 𝟙 Z) = 0) : φ = 𝟙 Z := by
  have h : (2 : ZMod 7) • (φ - 𝟙 Z) = 0 := by
    have := congrArg₂ (· - ·) h2 h4
    rw [← Preadditive.comp_sub, sub_zero, sub_sub_sub_cancel_left, ← sub_smul,
      Linear.comp_smul, Category.comp_id, show (4 : ZMod 7) - 2 = 2 by decide] at this
    exact this
  exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left (by decide))

/-- No wall from the trivial to the cubic region has one. -/
theorem no_wall_trivial_to_cubic (x : WallLabel CubicPair.folded) (hs : x.source = ⟨false⟩)
    (ht : x.target = ⟨true⟩) : ¬ HasCubicValues x := by
  obtain ⟨s, t, A⟩ := x
  subst hs ht
  rintro ⟨h2, hne⟩
  exact hne (eq_id_of_two_quadratics _ h2
    (twist_quadratic_of_right CubicPair.folded ⟨false⟩ ⟨true⟩ CubicPair.twist_trivial
      (4 : ZMod 7) CubicPair.inv_twist_quadratic A.obj))

/-- A line at two walls between the cubic and the trivial region, the first of which is followed by
the cubic region: it points into that region if it is positive and out of it if it is negative. -/
theorem exists_oriented_line (s : ℤˣ) :
    ∃ (x : LineLabel CubicPair.folded fun {n} f => CubicPair.regions (n := n) f)
      (h : 0 < x.size),
      x.sign ⟨0, h⟩ = s ∧ x.region ⟨1, Nat.succ_lt_succ h⟩ = (⟨true⟩ : ULift.{1} Bool) ∧
        (x.wall ⟨0, h⟩).1.source = ⟨decide (s = -1)⟩ ∧
        (x.wall ⟨0, h⟩).1.target = ⟨decide (s = 1)⟩ := by
  let r : Fin 3 → ULift.{1} Bool := fun j => ⟨decide (j.val = 1)⟩
  let x := transparentLine CubicPair.folded (fun {n} f => CubicPair.regions (n := n) f) (n := 2) r
    rfl (fun _ => s) (isRibbon_regionProduct _ fun _ => VecG.isRibbon_twist _)
  have hs : ∀ s : ℤˣ, r (if s = 1 then 0 else 1) = ⟨decide (s = -1)⟩ ∧
      r (if s = 1 then 1 else 0) = ⟨decide (s = 1)⟩ := by decide
  exact ⟨x, Nat.two_pos, rfl, rfl, (hs s).1, (hs s).2⟩

end Oriented

section Cubic

open DefectTQFT.RTDefect.GradedAlgebra

attribute [local instance] homDecEq

/-- The line of degree `1`. -/
abbrev degreeOne : Graded :=
  VecG.Obj.of (ZMod 7) _ PUnit fun _ => Multiplicative.ofAdd 1

/-- So inside this region they do not: the double braiding of the line of degree `1` is `4`. -/
theorem not_exists_wallFunctor_iso_tensor (hr : PUnit.unit ∈ ({PUnit.unit} : Finset PUnit.{2})) :
    ¬ ∃ e : gradedProduct.pairing ⋙ wallFunctor (C := GradedRegion) (θ := fun _ => gradedTwist)
          gradedWalls gradedRegions _ hr hr ≅
        (regionFunctor (k := ZMod 7) (C := GradedRegion) (θ := fun _ => gradedTwist)
          gradedRegions _ hr).prod (regionFunctor (k := ZMod 7) (C := GradedRegion)
            (θ := fun _ => gradedTwist) gradedRegions _ hr) ⋙ tensor _,
      NatTrans.IsMonoidal e.hom := by
  rintro ⟨e, he⟩
  let F := regionFunctor (k := ZMod 7) (C := GradedRegion) (θ := fun _ => gradedTwist)
    gradedRegions _ hr
  have h : Centralize (F.obj degreeOne) (F.obj degreeOne) :=
    centralize_of_wallFunctor_iso_tensor (C := GradedRegion) _ hr hr e degreeOne degreeOne
  have h' : F.map ((β_ degreeOne degreeOne).hom ≫ (β_ degreeOne degreeOne).hom) = F.map (𝟙 _) := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ F degreeOne degreeOne), F.map_comp,
      Functor.LaxBraided.braided_assoc, Functor.LaxBraided.braided, ← Category.assoc, h,
      Category.id_comp, F.map_id, Category.comp_id]
  exact absurd ((bijective_regionFunctor_map (k := ZMod 7) (C := GradedRegion)
    (θ := fun _ => gradedTwist) (E := gradedRegions) rfl hr _ _).1 h') (by decide)

/-- A scalar as an endomorphism of this line. -/
abbrev scaled (a : ZMod 7) : degreeOne ⟶ degreeOne :=
  a • 𝟙 degreeOne

/-- It has no other endomorphisms. -/
theorem exists_scaled (f : degreeOne ⟶ degreeOne) : ∃ a, f = scaled a :=
  ⟨VecG.mat f PUnit.unit PUnit.unit, VecG.hom_ext fun _ _ => (_root_.mul_one _).symm⟩

/-- Its twist is `2`. -/
theorem twist_degreeOne : gradedTwist.hom.app degreeOne = scaled 2 := by decide

/-- The object of a line is the line of degree `1`. -/
abbrev IsDegreeOne (x : GradedLine) : Prop :=
  HasObject x (r := PUnit.unit) degreeOne

/-- The unit labels a line without walls. -/
theorem exists_unit_without_walls :
    ∃ x : GradedLine, x.size = 0 ∧ HasObject x (r := PUnit.unit) (𝟙_ Graded) :=
  (exists_line_without_walls_iff (C := GradedRegion) (fun _ => VecG.isRibbon_twist _) PUnit.unit
    (𝟙_ Graded)).2 (VecG.isTwist_twist _).app_unit

/-- The line of degree `1`, of twist `2`, does not. -/
theorem not_exists_degreeOne_without_walls : ¬ ∃ x : GradedLine, x.size = 0 ∧ IsDegreeOne x := by
  refine fun h => absurd ((exists_line_without_walls_iff (C := GradedRegion)
    (fun _ => VecG.isRibbon_twist _) PUnit.unit degreeOne).1 h) ?_
  rw [twist_degreeOne]
  decide

/-- It labels a line at two equal walls: `3` squares to `2`. -/
theorem exists_degreeOne_two_equal_walls :
    ∃ x : GradedLine, x.size = 2 ∧ IsDegreeOne x ∧
      ∀ i j, (x.wall i).1 = (x.wall j).1 ∧ x.sign i = x.sign j := by
  let g : Aut degreeOne := ⟨scaled 3, scaled 5, by decide, by decide⟩
  have hg : (g * g).hom = scaled 2 := show scaled 3 ≫ scaled 3 = scaled 2 by decide
  exact (exists_line_at_equal_walls_iff (C := GradedRegion) (fun _ => VecG.isRibbon_twist _)
    PUnit.unit two_ne_zero degreeOne).2
      ⟨g, (congrArg Iso.hom (pow_two g)).trans (hg.trans twist_degreeOne.symm)⟩

/-- It labels no line at three equal walls, since `2` is no cube modulo `7`. -/
theorem not_exists_degreeOne_three_equal_walls :
    ¬ ∃ x : GradedLine, x.size = 3 ∧ IsDegreeOne x ∧
      ∀ i j, (x.wall i).1 = (x.wall j).1 ∧ x.sign i = x.sign j := by
  intro h
  obtain ⟨g, hg⟩ := (exists_line_at_equal_walls_iff (C := GradedRegion)
    (fun _ => VecG.isRibbon_twist _) PUnit.unit three_ne_zero degreeOne).1 h
  obtain ⟨a, ha⟩ := exists_scaled g.hom
  have h₃ : (scaled a ≫ scaled a) ≫ scaled a = scaled 2 := by
    rw [← ha, ← twist_degreeOne, ← hg, pow_succ', pow_two]
    rfl
  revert h₃
  clear ha
  revert a
  decide

/-- Two positive signs and a negative one have no symmetry. -/
theorem symmetry_signs (p : ℕ) (h0 : 0 < p) (h3 : p < 3) :
    ∃ i, (![1, 1, -1] : Fin 3 → ℤˣ) ((finRotate 3 ^ p) i) ≠ ![1, 1, -1] i := by
  interval_cases p <;> decide

/-- It labels a line at three transparent walls one of which is negative. -/
theorem exists_degreeOne_three_walls :
    ∃ x : GradedLine, x.size = 3 ∧ HEq x.sign (![1, 1, -1] : Fin 3 → ℤˣ) ∧ IsDegreeOne x :=
  exists_lineLabel_obj (C := GradedRegion) (fun _ => VecG.isRibbon_twist _) PUnit.unit
    three_ne_zero ![1, 1, -1] symmetry_signs degreeOne

end Cubic

end DefectTQFT.RTDefect

end
