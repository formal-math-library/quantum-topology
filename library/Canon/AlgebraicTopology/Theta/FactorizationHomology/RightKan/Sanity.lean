import Canon.AlgebraicTopology.Theta.FactorizationHomology.RightKan

universe u

namespace FactorizationHomologyRightKanSanity

open CategoryTheory Limits Opposite Simplicial

/-- A map into an empty space is a weak homotopy equivalence (its source is empty too).

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem weq_of_isEmpty {X Y : TopCat.{u}} (f : X ⟶ Y) (hY : IsEmpty Y) :
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map f) := by
  refine ⟨⟨fun a _ _ => ?_, fun b => ?_⟩, fun _ x => ?_⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact (hY.false (f a)).elim
  · obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact (hY.false b).elim
  · exact (hY.false (f x)).elim

/-- The empty presheaf on `Θₙ` is a Segal sheaf (the empty `(∞, n)`-category).

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem isSegalSheaf_empty (n : ℕ) :
    Theta.IsSegalSheaf ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of PEmpty.{u + 1})) :=
  fun _ _ => weq_of_isEmpty _ ⟨fun p => PEmpty.elim p.1.2.1⟩

/-- The empty flagged `(∞, n)`-category, as a Segal sheaf on `Θₙ`.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
def emptySegalSheaf (n : ℕ) : ObjectProperty.FullSubcategory (Theta.IsSegalSheaf.{u} (n := n)) :=
  ⟨(Functor.const (Theta n)ᵒᵖ).obj (TopCat.of PEmpty.{u + 1}), isSegalSheaf_empty n⟩

/-- The map from an empty space to the empty space.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
def toPEmpty {X : TopCat.{u}} (h : IsEmpty X) : X ⟶ TopCat.of PEmpty.{u + 1} :=
  TopCat.ofHom ⟨fun x => (h.false x).elim,
    ⟨fun s _ => by
      have : (fun x : X => (h.false x).elim : X → PEmpty) ⁻¹' s = ∅ :=
        Set.eq_empty_of_forall_notMem fun x => (h.false x).elim
      rw [this]
      exact isOpen_empty⟩⟩

/-- The homotopy limit of a diagram whose values are points is nonempty: every level of the
cosimplicial replacement is a terminal space, and the constant simplices at its point form a
point of the totalization.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem holim_nonempty_of_points {I : Type u} [SmallCategory I] (D : I ⥤ TopCat.{u})
    (h : ∀ i, Nonempty (D.obj i)) (hs : ∀ i, Subsingleton (D.obj i)) :
    Nonempty (TopCat.holim D) := by
  have hT : ∀ n, IsTerminal (D.cosimplicialReplacementCobar.obj n) := fun n =>
    IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun d ↦
        TopCat.ofHom (ContinuousMap.const _ (Classical.choice (h (d.obj (Fin.last _))))))
      (fun _ _ ↦ Pi.hom_ext _ _ fun d ↦ TopCat.ext fun _ ↦
        @Subsingleton.elim _ (hs (d.obj (Fin.last _))) _ _)
  have hfun : ∀ (n : SimplexCategory) (Y : TopCat.{u})
      (f g : Y ⟶ D.cosimplicialReplacementCobar.obj n), f = g :=
    fun n _ f g ↦ (hT n).hom_ext f g
  have hpt : ∀ (n : SimplexCategory) (a b : D.cosimplicialReplacementCobar.obj n), a = b :=
    fun n a b ↦ ConcreteCategory.congr_hom
      (hfun n (TopCat.of PUnit) (TopCat.ofHom (ContinuousMap.const _ a))
        (TopCat.ofHom (ContinuousMap.const _ b))) PUnit.unit
  have hmap : ∀ (A : TopCat.{u}) (n : SimplexCategory) (Y : TopCat.{u})
      (f g : Y ⟶ TopCat.of C(A, D.cosimplicialReplacementCobar.obj n)), f = g :=
    fun _ n _ _ _ ↦ TopCat.ext fun _ ↦ ContinuousMap.ext fun _ ↦ hpt n _ _
  exact ⟨(end_.lift (X := TopCat.of PUnit.{u + 1})
    (fun n ↦ TopCat.ofHom (ContinuousMap.const _ (ContinuousMap.const _
      ((hT n).from (TopCat.of PUnit.{u + 1}) PUnit.unit))))
    (fun _ _ _ ↦ hmap _ _ _ _ _)) PUnit.unit⟩

section RightKan

variable {I : Type} [SmallCategory I] {M : Type u} [Category.{u} M]

/-- (Definition 2.31, p. 15, the right Kan extension leg.) The value at `X` of the homotopy right
Kan extension is empty when some arrow `X ⟶ j T` has `G T = ∅`: on the vertex `0` of the
homotopy limit, the coordinate at that arrow is a point of `G T`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem pointwiseHomotopyRightKanExtension_obj_isEmpty (j : I ⥤ M) (G : I ⥤ TopCat.{u}) {X : M}
    {T : I} (h : X ⟶ j.obj T) (hT : IsEmpty (G.obj T)) :
    IsEmpty ((j.pointwiseHomotopyRightKanExtension G).obj X) := by
  refine ⟨fun x => ?_⟩
  let D := j.homotopyRanDiagram G X
  let d : ComposableArrows (j.homotopyRanIndex X) 0 :=
    ComposableArrows.mk₀ (AsSmall.up.obj (StructuredArrow.mk h))
  exact hT.false (Pi.π (fun d : ComposableArrows _ 0 ↦ D.obj (d.obj 0)) d
    ((show C(SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌), D.cosimplicialReplacementCobar.obj ⦋0⦌) from
      (end_.π _ ⦋0⦌ : TopCat.holim D ⟶ _) x) ((SSet.toTopSimplex.{u}.inv.app ⦋0⦌).hom default)))

/-- (Definition 2.31, p. 15, the right Kan extension leg on maps of coefficients.) The map
`Ran_j G ⟶ Ran_j G'` induced by `τ : G ⟶ G'` acts on the degree-`0` coordinate of a point of
the homotopy limit at the arrow `d = (X ⟶ j T)` by `τ_T`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem pointwiseHomotopyRightKanExtensionMap_zero_apply (j : I ⥤ M) {G G' : I ⥤ TopCat.{u}}
    (τ : G ⟶ G') (X : M) (x : (j.pointwiseHomotopyRightKanExtension G).obj X)
    (t : SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌))
    (d : ComposableArrows (j.homotopyRanIndex X) 0) :
    Pi.π (fun d : ComposableArrows _ 0 ↦ (j.homotopyRanDiagram G' X).obj (d.obj 0)) d
      ((show C(SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌),
          (j.homotopyRanDiagram G' X).cosimplicialReplacementCobar.obj ⦋0⦌) from
        (end_.π _ ⦋0⦌ : TopCat.holim (j.homotopyRanDiagram G' X) ⟶ _)
          ((j.pointwiseHomotopyRightKanExtensionMap τ).app X x)) t) =
    τ.app (AsSmall.down.obj (d.obj 0)).right
      (Pi.π (fun d : ComposableArrows _ 0 ↦ (j.homotopyRanDiagram G X).obj (d.obj 0)) d
        ((show C(SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌),
            (j.homotopyRanDiagram G X).cosimplicialReplacementCobar.obj ⦋0⦌) from
          (end_.π _ ⦋0⦌ : TopCat.holim (j.homotopyRanDiagram G X) ⟶ _) x) t)) := by
  have e := ConcreteCategory.congr_hom (end_.map_π (Functor.whiskerLeft
    (SSet.stdSimplex.op ⋙ TopCat.sSetCotensor) ((Functor.whiskeringLeft _ _ _).map
      (TopCat.cosimplicialReplacementNatTrans
        (Functor.whiskerLeft (AsSmall.down ⋙ StructuredArrow.proj X j) τ)))) ⦋0⦌) x
  refine (congrArg (fun φ => Pi.π (fun d : ComposableArrows _ 0 ↦
    (j.homotopyRanDiagram G' X).obj (d.obj 0)) d
      ((show C(SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌),
        (j.homotopyRanDiagram G' X).cosimplicialReplacementCobar.obj ⦋0⦌) from φ) t)) e).trans ?_
  exact ConcreteCategory.congr_hom (Limits.Pi.map_π
    (fun d : ComposableArrows (j.homotopyRanIndex X) (SimplexCategory.len ⦋0⦌) =>
      (Functor.whiskerLeft (AsSmall.down ⋙ StructuredArrow.proj X j) τ).app
        (d.obj (Fin.last _))) d) _

/-- Every object of the closure of the image of `j` under closed covers has an arrow to some
`j T`: an object of the image is isomorphic to some `j T`, and the vertex `X` of a closed cover
maps to `X′`.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem exists_hom_of_closedCoverClosure (J : ObjectProperty (Square M)) (j : I ⥤ M) {X : M}
    (hX : ObjectProperty.closedCoverClosure J j.essImage X) : ∃ T : I, Nonempty (X ⟶ j.obj T) := by
  induction hX with
  | of h =>
    obtain ⟨T, ⟨e⟩⟩ := h
    exact ⟨T, ⟨e.inv⟩⟩
  | iso _ e ih =>
    obtain ⟨T, ⟨f⟩⟩ := ih
    exact ⟨T, ⟨e.inv ≫ f⟩⟩
  | cover sq _ _ _ _ _ ih₂ _ _ =>
    obtain ⟨T, ⟨f⟩⟩ := ih₂
    exact ⟨T, ⟨sq.f₁₂ ≫ f⟩⟩

end RightKan

section Concrete

/-- The functor `{false, true} → {0 < 1 < 2}`, `false ↦ 1`, `true ↦ 2`.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
def twoPoints : Discrete Bool ⥤ Fin 3 :=
  Discrete.functor fun b => if b then 2 else 1

/-- The coefficients `false ↦ ∅`, `true ↦ ∗`.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
def emptyPoint : Discrete Bool ⥤ TopCat.{0} :=
  Discrete.functor fun b => if b then TopCat.of PUnit else TopCat.of PEmpty

/-- The slice `0/j` holds the arrow `0 ≤ 2` to `j true`, whose value is the point.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem slice_has_point : Nonempty ((0 : Fin 3) ⟶ twoPoints.obj ⟨true⟩) ∧
    Nonempty (emptyPoint.obj ⟨true⟩) :=
  ⟨⟨homOfLE (by decide)⟩, ⟨(PUnit.unit : PUnit)⟩⟩

/-- (Definition 2.31, p. 15.) On the concrete input above the right Kan extension at `0` is
empty: a homotopy limit over `0/j = {0 ≤ 1, 0 ≤ 2}` of `∅` and `∗`. A homotopy colimit over the
same slice would contain the point of `∗`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem twoPoints_ran_zero_isEmpty :
    IsEmpty ((twoPoints.pointwiseHomotopyRightKanExtension emptyPoint).obj 0) :=
  pointwiseHomotopyRightKanExtension_obj_isEmpty twoPoints emptyPoint (T := ⟨false⟩)
    (homOfLE (by decide)) (show IsEmpty PEmpty from inferInstance)

/-- (Definition 2.31, p. 15.) On the same input the right Kan extension at `2` is nonempty: the
slice `2/j` holds only `2 ≤ 2 = j true`, whose value is the point. A homotopy limit of `G` over
all of `{false, true}`, not over the slice, would be empty.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem twoPoints_ran_two_nonempty :
    Nonempty ((twoPoints.pointwiseHomotopyRightKanExtension emptyPoint).obj 2) := by
  refine holim_nonempty_of_points _ (fun i => ?_) (fun i => ?_)
  · obtain ⟨⟨⟨⟨⟩⟩, ⟨b⟩, f⟩⟩ := i
    cases b
    · exact absurd (leOfHom f) (by decide)
    · exact ⟨(PUnit.unit : PUnit)⟩
  · obtain ⟨⟨⟨⟨⟩⟩, ⟨b⟩, f⟩⟩ := i
    cases b
    · exact absurd (leOfHom f) (by decide)
    · exact (inferInstance : Subsingleton PUnit)

/-- The value at `0` through the right Kan extension functor of the coefficients.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem twoPoints_ranFunctor_zero_isEmpty :
    IsEmpty ((twoPoints.pointwiseHomotopyRightKanExtensionFunctor.obj emptyPoint).obj 0) :=
  twoPoints_ran_zero_isEmpty

end Concrete

section Theta

variable {n : ℕ} {M : Type u} [Category.{u} M]

/-- (Definition 2.31, p. 15, first leg.) The right Kan extension of the empty `(∞, n)`-category
along `Θₙᵒᵖ → cDiskᵛᶠʳₙ` is empty at every compact disk.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem compactDiskRightKan_empty_obj_isEmpty (J : ObjectProperty (Square M))
    (j : (Theta n)ᵒᵖ ⥤ M) (X : Theta.CompactDiskCategory n J j) :
    IsEmpty ((Theta.compactDiskRightKan J j (emptySegalSheaf.{u} n)).obj X) := by
  obtain ⟨T, ⟨f⟩⟩ := exists_hom_of_closedCoverClosure J j X.property
  exact pointwiseHomotopyRightKanExtension_obj_isEmpty j _ f
    (show IsEmpty PEmpty from inferInstance)

/-- (Definition 2.31, p. 15, pointed first leg.) The right Kan extension of the empty presheaf
along `Θₙ,∅ᵒᵖ → Diskᵛᶠʳₙ` is empty at every disk.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem diskRightKan_empty_obj_isEmpty (J : ObjectProperty (Square M))
    (j : (Theta.ZeroPointed n)ᵒᵖ ⥤ M) (X : Theta.DiskCategory n J j) :
    IsEmpty ((Theta.diskRightKan J j
      ((Functor.const _).obj (TopCat.of PEmpty.{u + 1}))).obj X) := by
  obtain ⟨T, ⟨f⟩⟩ := exists_hom_of_closedCoverClosure J j X.property
  exact pointwiseHomotopyRightKanExtension_obj_isEmpty j _ f
    (show IsEmpty PEmpty from inferInstance)

/-- (Definition 2.31, p. 15.) Factorization homology of the empty `(∞, n)`-category is empty at
every object of `M`: each summand `F(D) × |B(Disk_{/X})_{D/}|` of the homotopy colimit has an
empty first factor, the right Kan extension at the disk `D`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem factorizationHomology_empty_obj_isEmpty (J : ObjectProperty (Square M))
    (j : (Theta n)ᵒᵖ ⥤ M) (X : M) :
    IsEmpty ((Theta.factorizationHomology J j (emptySegalSheaf.{u} n)).obj X) := by
  have f : (Theta.factorizationHomology J j (emptySegalSheaf.{u} n)).obj X ⟶
      TopCat.of PEmpty.{u + 1} :=
    coend.desc (fun d => CartesianMonoidalCategory.fst _ _ ≫
        toPEmpty (compactDiskRightKan_empty_obj_isEmpty J j d.left))
      (by intro _ _ _; ext x; exact Subsingleton.elim (α := PEmpty) _ _)
  exact ⟨fun x => PEmpty.elim (f x)⟩

/-- (Definition 2.31, p. 15.) Pointed factorization homology of the empty presheaf on `Θₙ,∅` is
empty at every object of `M`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem pointedFactorizationHomology_empty_obj_isEmpty (J : ObjectProperty (Square M))
    (j : (Theta.ZeroPointed n)ᵒᵖ ⥤ M) (X : M) :
    IsEmpty ((Theta.pointedFactorizationHomology J j
      ((Functor.const _).obj (TopCat.of PEmpty.{u + 1}))).obj X) := by
  have f : (Theta.pointedFactorizationHomology J j
      ((Functor.const _).obj (TopCat.of PEmpty.{u + 1}))).obj X ⟶ TopCat.of PEmpty.{u + 1} :=
    coend.desc (fun d => CartesianMonoidalCategory.fst _ _ ≫
        toPEmpty (diskRightKan_empty_obj_isEmpty J j d.left))
      (by intro _ _ _; ext x; exact Subsingleton.elim (α := PEmpty) _ _)
  exact ⟨fun x => PEmpty.elim (f x)⟩

/-- (Definition 2.31, p. 15.) The functor `∫ : fCatₙ → Fun(cMfdᵛᶠʳₙ, Spaces)` sends the empty
`(∞, n)`-category to the functor that is empty at every object.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem factorizationHomologyFunctor_empty_obj_isEmpty (J : ObjectProperty (Square M))
    (j : (Theta n)ᵒᵖ ⥤ M) (X : M) :
    IsEmpty (((Theta.factorizationHomologyFunctor J j).obj (emptySegalSheaf.{u} n)).obj X) :=
  factorizationHomology_empty_obj_isEmpty J j X

/-- (Definition 2.31, p. 15.) The pointed functor sends the empty presheaf on `Θₙ,∅` to the
functor that is empty at every object.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem pointedFactorizationHomologyFunctor_empty_obj_isEmpty (J : ObjectProperty (Square M))
    (j : (Theta.ZeroPointed n)ᵒᵖ ⥤ M) (X : M) :
    IsEmpty (((Theta.pointedFactorizationHomologyFunctor J j).obj
      ((Functor.const _).obj (TopCat.of PEmpty.{u + 1}))).obj X) :=
  pointedFactorizationHomology_empty_obj_isEmpty J j X

/-- The object map of `∫` is `Theta.factorizationHomology` (by definition).
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem factorizationHomologyFunctor_obj (J : ObjectProperty (Square M)) (j : (Theta n)ᵒᵖ ⥤ M)
    (C : ObjectProperty.FullSubcategory (Theta.IsSegalSheaf.{u} (n := n))) :
    (Theta.factorizationHomologyFunctor J j).obj C = Theta.factorizationHomology J j C :=
  rfl

end Theta

end FactorizationHomologyRightKanSanity
