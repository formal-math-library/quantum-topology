import Canon.Lemmas.DerivedGeometry.AffineMorphism.Atlas
import Canon.Lemmas.DerivedGeometry.ArtinStack.FibreProducts
import Canon.Lemmas.DerivedGeometry.ArtinStack.Levels
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence

/-!
# Artin stacks of all levels along equivalences

An equivalence of prestacks carries Artin stacks of each level to Artin stacks of that level, and
affines smooth over the one to affines smooth over the other.

## Main results

* `DerivedGeometry.isSmoothOfLevel_iff_of_isEquivalence`: smooth affines.
* `DerivedGeometry.isArtinOfLevel_iff_of_isEquivalence`: Artin stacks.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry

/-- The edges from two initial points to a third point lie over `S` together. -/
theorem mem_iff_of_isStronglyInitial {B Y : SSet.{u}} [Quasicategory Y] (q : Y ⟶ B)
    {S : Set (B _⦋1⦌)} (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S) {s t x : Y _⦋0⦌}
    (hs : IsStronglyInitial s) (ht : IsStronglyInitial t) (σ : Edge s x) (τ : Edge t x) :
    q.app _ σ.edge ∈ S ↔ q.app _ τ.edge ∈ S := by
  have key : ∀ {s t : Y _⦋0⦌}, IsStronglyInitial s → IsStronglyInitial t → ∀ (σ : Edge s x)
      (τ : Edge t x), q.app _ σ.edge ∈ S → q.app _ τ.edge ∈ S := fun hs ht σ τ h => by
    obtain ⟨i⟩ := ht.nonempty_edge _
    obtain ⟨c⟩ := ht.nonempty_compStruct i σ τ
    have := hcomp (c.map q).simplex (by
      rw [(c.map q).d₂]
      exact hinv _ ((ht.isInvertibleEdge hs i).map q)) (by
      rw [(c.map q).d₀]
      exact h)
    rwa [(c.map q).d₁] at this
  exact ⟨key hs ht σ τ, key ht hs τ σ⟩

variable {k : Type u} [CommRing k] {Y Y' : Over (animatedAlgebras k)}

/-- **Fibre products of affines along an equivalence** are equivalent, and their points are smooth
over the second affine together. -/
theorem exists_isEquivalence_fibreProduct (hY : leftFibrations Y.hom) (hY' : leftFibrations Y'.hom)
    (F : Y ⟶ Y') (hF : InfinityCat.IsEquivalence F.left) {y z : AffineOver Y}
    {y' z' : AffineOver Y'} (j : Edge y' (F.left.app _ y)) (hj : IsInvertibleEdge j)
    (i : Edge z' (F.left.app _ z)) (hi : IsInvertibleEdge i) :
    ∃ Φ : y.fibreProduct z ⟶ y'.fibreProduct z', InfinityCat.IsEquivalence Φ.left ∧
      ∀ w : AffineOver (y.fibreProduct z),
        animatedAlgebras.IsSmooth (Y'.hom.app _ (pointFibreProduct.edge (Φ.left.app _ w))) ↔
          animatedAlgebras.IsSmooth (Y.hom.app _ (pointFibreProduct.edge w)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.left := quasicategory_of_leftFibrations hY
  have : Quasicategory Y'.left := quasicategory_of_leftFibrations hY'
  have hcomp := Prestack.isSmooth_δ_one (k := k)
  have hinv : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (e : Edge a b), IsInvertibleEdge e →
      animatedAlgebras.IsSmooth e.edge := animatedAlgebras.isSmooth_of_isInvertibleEdge
  obtain ⟨f, hf, hfe⟩ := exists_isEquivalence_slices hY hY' (Over.w F) j hj
  obtain ⟨g, hg, hge⟩ := exists_isEquivalence_slices hY hY' (Over.w F) i hi
  let sq := isPullback_fibreProduct y.toStack z.toStack
  let sq' := isPullback_fibreProduct y'.toStack z'.toStack
  let Φ : (pointFibreProduct y.toStack z : SSet.{u + 1}) ⟶
      (pointFibreProduct y'.toStack z' : SSet.{u + 1}) :=
    sq'.lift (((pointFibreProduct y.toStack z).ι ≫ fst _ _) ≫ f)
      (((pointFibreProduct y.toStack z).ι ≫ snd _ _) ≫ g)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf).trans ((sq.w_assoc F.left).trans
        ((congrArg (_ ≫ ·) hg).symm.trans (Category.assoc _ _ _).symm))))
  have h₁ : Φ ≫ (pointFibreProduct y'.toStack z').ι ≫ fst _ _ =
      ((pointFibreProduct y.toStack z).ι ≫ fst _ _) ≫ f := sq'.lift_fst _ _ _
  have h₂ : Φ ≫ (pointFibreProduct y'.toStack z').ι ≫ snd _ _ =
      ((pointFibreProduct y.toStack z).ι ≫ snd _ _) ≫ g := sq'.lift_snd _ _ _
  refine ⟨Over.homMk Φ ?_, isEquivalence_of_isPullback sq sq' (altSlice.leftFibrations_forget _)
    (altSlice.leftFibrations_forget _) hF hfe hf hge hg h₁ h₂, fun w => ?_⟩
  · change Φ ≫ (pointFibreProduct y'.toStack z').ι ≫ fst _ _ ≫ y'.toStack ≫ Y'.hom =
      (pointFibreProduct y.toStack z).ι ≫ fst _ _ ≫ y.toStack ≫ Y.hom
    have h := congrArg (· ≫ y'.toStack ≫ Y'.hom) h₁
    simp only [Category.assoc] at h
    rw [h, reassoc_of% hf, Over.w F]
  · have hz := HomInitial.isStronglyInitial_identity z
    have hz' := HomInitial.isStronglyInitial_identity z'
    obtain ⟨σ⟩ := hz.nonempty_edge w.1.2
    have hw : (Φ.app (op ⦋0⦌) w).1.2 = g.app _ w.1.2 := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) w
      exact h
    obtain ⟨σ'⟩ := hz'.nonempty_edge (Φ.app _ w).1.2
    have := quasicategory_of_leftFibrations
      (altSlice.leftFibrations_forget (SSet.const z' : Δ[0] ⟶ Y'.left))
    refine (slicePointEdge_mem_iff Y'.hom (S := {e | animatedAlgebras.IsSmooth e}) hcomp hinv
      σ').trans ((mem_iff_of_isStronglyInitial (z'.toStack ≫ Y'.hom)
        (S := {e | animatedAlgebras.IsSmooth e}) hcomp hinv hz' (hge.isStronglyInitial_app hz) σ'
        ((σ.map g).ofEq rfl hw.symm)).trans (Iff.trans (iff_of_eq ?_)
          (slicePointEdge_mem_iff Y.hom (S := {e | animatedAlgebras.IsSmooth e}) hcomp hinv
            σ).symm))
    have h : (g ≫ z'.toStack ≫ Y'.hom).app _ σ.edge = Y.hom.app _ (z.toStack.app _ σ.edge) := by
      rw [reassoc_of% hg, Over.w F]
      rfl
    exact congrArg animatedAlgebras.IsSmooth h

/-- **Smooth affines along an equivalence.**  An equivalence that carries `y` to an affine joined to
`y'` by an invertible edge makes them smooth of the same levels. -/
theorem isSmoothOfLevel_iff_of_isEquivalence (n : ℕ) : ∀ {Y Y' : Over (animatedAlgebras k)},
    leftFibrations Y.hom → leftFibrations Y'.hom → ∀ F : Y ⟶ Y', InfinityCat.IsEquivalence F.left →
    ∀ {y : AffineOver Y} {y' : AffineOver Y'} (j : Edge y' (F.left.app _ y)), IsInvertibleEdge j →
      (IsSmoothOfLevel n Y y ↔ IsSmoothOfLevel n Y' y') := by
  have := animatedAlgebras.quasicategory k
  have hcomp := Prestack.isSmooth_δ_one (k := k)
  have hinv : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (e : Edge a b), IsInvertibleEdge e →
      animatedAlgebras.IsSmooth e.edge := animatedAlgebras.isSmooth_of_isInvertibleEdge
  induction n with
  | zero =>
    intro Y Y' hY hY' F hF y y' j hj
    have : Quasicategory Y.left := quasicategory_of_leftFibrations hY
    have : Quasicategory Y'.left := quasicategory_of_leftFibrations hY'
    refine ⟨fun h => ⟨animatedAlgebras.quasicategory k, hY',
      MorphismProperty.comp_mem leftHornInclusions.rlp y'.toStack Y'.hom
        (altSlice.leftFibrations_forget (SSet.const y' : Δ[0] ⟶ Y'.left)) hY', fun z' => ?_⟩,
      fun h => ⟨animatedAlgebras.quasicategory k, hY,
      MorphismProperty.comp_mem leftHornInclusions.rlp y.toStack Y.hom
        (altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ Y.left)) hY, fun z => ?_⟩⟩
    · obtain ⟨_, _, _, h⟩ := h
      obtain ⟨z, i, hi⟩ := hF.exists_invertible_edge_app z'
      obtain ⟨Φ, hΦ, hs⟩ := exists_isEquivalence_fibreProduct hY hY' F hF j hj i hi
      obtain ⟨c, hc, hcs⟩ := h z
      exact ⟨_, hΦ.isStronglyInitial_app hc, (hs c).2 hcs⟩
    · obtain ⟨_, _, _, h⟩ := h
      obtain ⟨Φ, hΦ, hs⟩ := exists_isEquivalence_fibreProduct hY hY' F hF j hj (Edge.id _)
        (isInvertibleEdge_id _)
      obtain ⟨c', hc', hcs⟩ := h (F.left.app _ z)
      obtain ⟨c, hc⟩ := (exists_isStronglyInitial_iff_of_isEquivalence hΦ).2 ⟨c', hc'⟩
      refine ⟨c, hc, (hs c).1 ?_⟩
      obtain ⟨e⟩ := hc'.nonempty_edge (Φ.left.app _ c)
      have he := hinv _ ((hc'.isInvertibleEdge (hΦ.isStronglyInitial_app hc) e).map
        (y'.fibreProduct (F.left.app _ z)).hom)
      exact edge_mem_of_edge Y'.hom (S := {e | animatedAlgebras.IsSmooth e}) hcomp hinv hcs e he
  | succ n ih =>
    intro Y Y' hY hY' F hF y y' j hj
    have : Quasicategory Y.left := quasicategory_of_leftFibrations hY
    have : Quasicategory Y'.left := quasicategory_of_leftFibrations hY'
    refine ⟨fun h z' w' hw' => ?_, fun h z w hw => ?_⟩
    · obtain ⟨z, i, hi⟩ := hF.exists_invertible_edge_app z'
      obtain ⟨Φ, hΦ, hs⟩ := exists_isEquivalence_fibreProduct hY hY' F hF j hj i hi
      obtain ⟨w, m, hm⟩ := hΦ.exists_invertible_edge_app w'
      have := hΦ.2.1
      obtain ⟨M⟩ := hm.nonempty_invStruct
      have hl : IsInvertibleEdge M.inv := ⟨m, m, ⟨M.invHomId⟩, ⟨M.homInvId⟩⟩
      have he := hinv _ (hl.map (y'.fibreProduct z').hom)
      exact edge_mem_of_edge Y'.hom (S := {e | animatedAlgebras.IsSmooth e}) hcomp hinv
        ((hs w).2 (h z w ((ih (leftFibrations_fibreProduct hY _ _)
          (leftFibrations_fibreProduct hY' _ _) Φ hΦ m hm).2 hw'))) M.inv he
    · obtain ⟨Φ, hΦ, hs⟩ := exists_isEquivalence_fibreProduct hY hY' F hF j hj (Edge.id _)
        (isInvertibleEdge_id _)
      exact (hs w).1 (h _ _ ((ih (leftFibrations_fibreProduct hY _ _)
        (leftFibrations_fibreProduct hY' _ _) Φ hΦ (Edge.id _) (isInvertibleEdge_id _)).1 hw))

/-- **A family that covers a prestack** covers every equivalent one. -/
theorem isJointlySurjective_app_of_isEquivalence {B X X' : SSet.{u + 1}}
    {π : B ⟶ nerve (CommAlgCat.{u} k)} {q : X' ⟶ B} {F : X ⟶ X'} (hF : InfinityCat.IsEquivalence F)
    {ι : Type (u + 1)} {v : ι → X _⦋0⦌} (hv : IsJointlySurjective π (F ≫ q) v) :
    IsJointlySurjective π q fun i => F.app _ (v i) := by
  have := hF.2.1
  intro y' p
  obtain ⟨y, j, g, -, ⟨t⟩, -⟩ := hF.exists_invertible_edge_app y'
  have h : pointMap π q j ≫ pointMap π q g = 𝟙 _ := by
    refine (nerve.homEquiv_comp (t.map (q ≫ π))).trans ?_
    rw [SSet.Edge.map_id]
    exact nerve.homEquiv_id _
  obtain ⟨i, z, e, e', hr⟩ := hv y (PrimeSpectrum.comap (pointMap π q g).hom.toRingHom p)
  obtain ⟨c, ⟨s⟩⟩ := InfinityCat.exists_compStruct j (e.map F)
  refine ⟨i, F.app _ z, c, e'.map F, mem_range_pointMap_comp π q s ?_ hr⟩
  change PrimeSpectrum.comap (pointMap π q j ≫ pointMap π q g).hom.toRingHom p = p
  rw [h]
  rfl

/-- The pairs of points of a prestack over one algebra form a prestack. -/
theorem leftFibrations_fibreProduct_self (hY : leftFibrations Y.hom) :
    leftFibrations (((fibreProduct Y.hom Y.hom).ι ≫ fst _ _) ≫ Y.hom) :=
  MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct _ _).flip hY) hY

/-- The base changes of the diagonal of a prestack are prestacks. -/
theorem leftFibrations_diagonalFibre (hY : leftFibrations Y.hom)
    (z : (fibreProduct Y.hom Y.hom : SSet.{u + 1}) _⦋0⦌) :
    leftFibrations (diagonalFibre Y z).hom :=
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (fibreProduct Y.hom Y.hom : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (leftFibrations_fibreProduct_self hY)
  MorphismProperty.comp_mem leftHornInclusions.rlp
    ((pointFibreProduct (diagonal Y.hom) z).ι ≫ fst _ _) Y.hom
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct _ _).flip (altSlice.leftFibrations_forget _)) hY

/-- **Base changes of the diagonal along an equivalence** are equivalent. -/
theorem exists_isEquivalence_diagonalFibre (hY : leftFibrations Y.hom)
    (hY' : leftFibrations Y'.hom) (F : Y ⟶ Y') (hF : InfinityCat.IsEquivalence F.left)
    (z' : (fibreProduct Y'.hom Y'.hom : SSet.{u + 1}) _⦋0⦌) :
    ∃ (z : (fibreProduct Y.hom Y.hom : SSet.{u + 1}) _⦋0⦌)
      (Φ : diagonalFibre Y z ⟶ diagonalFibre Y' z'), InfinityCat.IsEquivalence Φ.left := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (fibreProduct Y.hom Y.hom : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (leftFibrations_fibreProduct_self hY)
  have : Quasicategory (fibreProduct Y'.hom Y'.hom : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (leftFibrations_fibreProduct_self hY')
  let sq := isPullback_fibreProduct Y.hom Y.hom
  let sq' := isPullback_fibreProduct Y'.hom Y'.hom
  let P : (fibreProduct Y.hom Y.hom : SSet.{u + 1}) ⟶ (fibreProduct Y'.hom Y'.hom : SSet.{u + 1}) :=
    sq'.lift (((fibreProduct Y.hom Y.hom).ι ≫ fst _ _) ≫ F.left)
      (((fibreProduct Y.hom Y.hom).ι ≫ snd _ _) ≫ F.left) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Over.w F)).trans (sq.w.trans
          ((congrArg (_ ≫ ·) (Over.w F)).symm.trans (Category.assoc _ _ _).symm))))
  have h₁ : P ≫ (fibreProduct Y'.hom Y'.hom).ι ≫ fst _ _ =
      ((fibreProduct Y.hom Y.hom).ι ≫ fst _ _) ≫ F.left := sq'.lift_fst _ _ _
  have h₂ : P ≫ (fibreProduct Y'.hom Y'.hom).ι ≫ snd _ _ =
      ((fibreProduct Y.hom Y.hom).ι ≫ snd _ _) ≫ F.left := sq'.lift_snd _ _ _
  have hw : F.left ≫ Y'.hom = Y.hom ≫ 𝟙 _ := (Over.w F).trans (Category.comp_id _).symm
  have hP : InfinityCat.IsEquivalence P := isEquivalence_of_isPullback sq sq' hY hY'
    (isEquivalence_of_isIso (𝟙 _)) hF hw hF hw h₁ h₂
  obtain ⟨z, j, hj⟩ := hP.exists_invertible_edge_app z'
  obtain ⟨g, hg, hge⟩ := exists_isEquivalence_slices (leftFibrations_fibreProduct_self hY)
    (leftFibrations_fibreProduct_self hY') (F := P)
    (by rw [← Category.assoc, h₁, Category.assoc, Over.w F]) j hj
  let sqz := isPullback_fibreProduct (diagonal Y.hom) (altSlice.forget (SSet.const z : Δ[0] ⟶ _))
  let sqz' := isPullback_fibreProduct (diagonal Y'.hom)
    (altSlice.forget (SSet.const z' : Δ[0] ⟶ _))
  have hd : F.left ≫ diagonal Y'.hom = diagonal Y.hom ≫ P := by
    refine sq'.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h₁]
      rfl
    · rw [Category.assoc, Category.assoc, h₂]
      rfl
  let Φ : (pointFibreProduct (diagonal Y.hom) z : SSet.{u + 1}) ⟶
      (pointFibreProduct (diagonal Y'.hom) z' : SSet.{u + 1}) :=
    sqz'.lift (((pointFibreProduct (diagonal Y.hom) z).ι ≫ fst _ _) ≫ F.left)
      (((pointFibreProduct (diagonal Y.hom) z).ι ≫ snd _ _) ≫ g) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hd).trans ((sqz.w_assoc P).trans
          ((congrArg (_ ≫ ·) hg).symm.trans (Category.assoc _ _ _).symm))))
  have h₃ : Φ ≫ (pointFibreProduct (diagonal Y'.hom) z').ι ≫ fst _ _ =
      ((pointFibreProduct (diagonal Y.hom) z).ι ≫ fst _ _) ≫ F.left := sqz'.lift_fst _ _ _
  refine ⟨z, Over.homMk Φ ?_, isEquivalence_of_isPullback sqz sqz'
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _) hP hF hd hge hg h₃
    (sqz'.lift_snd _ _ _)⟩
  change Φ ≫ (pointFibreProduct (diagonal Y'.hom) z').ι ≫ fst _ _ ≫ Y'.hom =
    (pointFibreProduct (diagonal Y.hom) z).ι ≫ fst _ _ ≫ Y.hom
  have h := congrArg (· ≫ Y'.hom) h₃
  simp only [Category.assoc] at h
  rw [h, Over.w F]

/-- **An equivalence carries Artin stacks** of each level to Artin stacks of that level. -/
theorem isArtinOfLevel_of_isEquivalence (n : ℕ) : ∀ {Y Y' : Over (animatedAlgebras k)},
    leftFibrations Y.hom → leftFibrations Y'.hom → ∀ F : Y ⟶ Y', InfinityCat.IsEquivalence F.left →
      IsArtinOfLevel n Y → IsArtinOfLevel n Y' := by
  induction n with
  | zero =>
    rintro Y Y' - - F hF ⟨y, hy⟩
    exact ⟨_, hF.isStronglyInitial_app hy⟩
  | succ n ih =>
    rintro Y Y' hY hY' F hF ⟨hd, ι, hι, v, hv, hj⟩
    refine ⟨fun z' => ?_, ι, hι, fun i => F.left.app _ (v i), fun i => ?_, ?_⟩
    · obtain ⟨z, Φ, hΦ⟩ := exists_isEquivalence_diagonalFibre hY hY' F hF z'
      exact ih (leftFibrations_diagonalFibre hY z) (leftFibrations_diagonalFibre hY' z') Φ hΦ (hd z)
    · have := hF.2.1
      exact (isSmoothOfLevel_iff_of_isEquivalence (n + 1) hY hY' F hF (Edge.id _)
        (isInvertibleEdge_id _)).1 (hv i)
    · exact isJointlySurjective_app_of_isEquivalence hF (by rwa [Over.w F])

/-- **Equivalent prestacks are Artin stacks of the same levels.** -/
theorem isArtinOfLevel_iff_of_isEquivalence (n : ℕ) (hY : leftFibrations Y.hom)
    (hY' : leftFibrations Y'.hom) (F : Y ⟶ Y') (hF : InfinityCat.IsEquivalence F.left) :
    IsArtinOfLevel n Y ↔ IsArtinOfLevel n Y' := by
  have := animatedAlgebras.quasicategory k
  have := hF.1
  have := hF.2.1
  obtain ⟨-, G, hG, h₁, h₂⟩ := hF.isEquivalenceOver (leftFibrations.isCoCartesianFibration hY)
    (leftFibrations.isCoCartesianFibration hY') (Over.w F)
  exact ⟨isArtinOfLevel_of_isEquivalence n hY hY' F hF, isArtinOfLevel_of_isEquivalence n hY' hY
    (Over.homMk G hG) ⟨hF.2.1, hF.1, F.left, h₂.areNaturallyEquivalent.symm,
      h₁.areNaturallyEquivalent.symm⟩⟩

end DerivedGeometry
