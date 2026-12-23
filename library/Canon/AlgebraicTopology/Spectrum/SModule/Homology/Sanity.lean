import Canon.AlgebraicTopology.Spectrum.HomotopySpectralObject.Sanity
import Canon.AlgebraicTopology.Spectrum.SModule.CellModule.Sanity
import Canon.AlgebraicTopology.Spectrum.SModule.Homology
import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.ZeroModule
import Canon.Lemmas.ComplementaryLemmas.SkeletalFiltration.OneCell

/-!
# Tests for cell structures and the Atiyah–Hirzebruch spectral sequences

* A cell complex without cells is an isomorphism, and so are the rounds and the subcomplexes without
  cells. A complex of dimension at most `n` is its own `n`-skeleton, and below the dimension of all
  cells the skeleton is the source of the complex.
* In a CW complex the boundary of a cell of least dimension lies in the source.
* The cofiber of the sphere module in its cone has one cell: its skeleta are zero below dimension
  `1` and everything from there on.
* An initial module is filtered by itself, without cells.
* A column of the spectral sequence vanishes on every page when the two skeleta next to it agree.
* Example: the module with one point over a discrete monoid with zero has the zero spectral
  sequence.
-/

noncomputable section

namespace CoordinateFree.LSmashStructure.SAlgebra

universe w u v

open CategoryTheory Limits HomotopicalAlgebra Module ComplementaryLemmas ZeroObject

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra}

section Cells

variable {S D : ℤ → R.Mod} {i : ∀ n, S n ⟶ D n} {X M : R.Mod} {f : X ⟶ M}

/-- A round of a cell complex without cells is an isomorphism. -/
theorem RelCellStructure.isIso_map_succ (c : RelCellStructure.{w} i f) (j : ℕ)
    (h : ∀ γ : c.Cells, γ.j ≠ j) : IsIso (c.F.map (homOfLE (Order.le_succ j))) := by
  let a := c.attachCells j (not_isMax j)
  have : IsEmpty a.ι := ⟨fun k => h ⟨j, not_isMax j, k⟩ rfl⟩
  have hm : IsIso a.m := ⟨a.isColimit₂.desc (Cofan.mk _ fun k => isEmptyElim k),
    Cofan.IsColimit.hom_ext a.isColimit₁ _ _ fun k => isEmptyElim k,
    Cofan.IsColimit.hom_ext a.isColimit₂ _ _ fun k => isEmptyElim k⟩
  exact (MorphismProperty.isomorphisms R.Mod).of_isPushout a.isPushout hm

/-- A cell complex without cells is an isomorphism. -/
theorem RelCellStructure.isIso_of_isEmpty (c : RelCellStructure.{w} i f) [IsEmpty c.Cells] :
    IsIso f :=
  (MorphismProperty.isomorphisms R.Mod).transfiniteCompositionsOfShape_le _ _
    ⟨{ c.toTransfiniteCompositionOfShape with
        map_mem := fun j _ => c.isIso_map_succ j fun γ => isEmptyElim γ }⟩

/-- When a round attaches no cells to `M`, then it attaches none to a subcomplex. -/
theorem RelCellStructure.Subcomplex.isIso_map_succ {c : RelCellStructure.{w} i f}
    (K : c.Subcomplex) (j : ℕ) (h : ∀ γ : c.Cells, γ.j ≠ j) :
    IsIso (K.str.F.map (homOfLE (Order.le_succ j))) :=
  K.str.isIso_map_succ j fun γ hγ => h (K.cellMap γ) ((K.cellMap_j γ).trans hγ)

/-- A subcomplex without cells is the source of the complex. -/
theorem RelCellStructure.Subcomplex.exists_iso_of_isEmpty {c : RelCellStructure.{w} i f}
    (K : c.Subcomplex) [IsEmpty K.str.Cells] : ∃ e : X ≅ K.obj, e.hom ≫ K.ι = f :=
  have := K.str.isIso_of_isEmpty
  ⟨asIso K.base, K.base_ι⟩

/-- A complex of dimension at most `n` is its own `n`-skeleton. -/
theorem RelCellStructure.Subcomplex.IsSkeleton.surjective {c : RelCellStructure.{w} i f}
    {K : c.Subcomplex} {n : ℤ} (hK : K.IsSkeleton n) (h : ∀ γ : c.Cells, (γ.i : ℤ) ≤ n) :
    Function.Surjective K.cellMap := fun γ => (hK γ).2 (h γ)

/-- Below the dimension of all cells the skeleton is the source of the complex. -/
theorem RelCellStructure.Subcomplex.IsSkeleton.exists_iso {c : RelCellStructure.{w} i f}
    {K : c.Subcomplex} {n : ℤ} (hK : K.IsSkeleton n) (h : ∀ γ : c.Cells, n < (γ.i : ℤ)) :
    ∃ e : X ≅ K.obj, e.hom ≫ K.ι = f :=
  have : IsEmpty K.str.Cells := ⟨fun γ => (h (K.cellMap γ)).not_ge ((hK _).1 ⟨γ, rfl⟩)⟩
  K.exists_iso_of_isEmpty

/-- In a CW complex the boundary of a cell of least dimension lies in the source. -/
theorem RelCellStructure.IsCW.exists_comp_eq {c : RelCellStructure.{w} i f} (hc : c.IsCW)
    (γ : c.Cells) (hγ : ∀ δ : c.Cells, (γ.i : ℤ) ≤ δ.i) :
    ∃ a : S γ.i ⟶ X, a ≫ f = (c.attachCells γ.j γ.hj).cofan₁.inj γ.k ≫
      (c.attachCells γ.j γ.hj).g₁ ≫ c.incl.app γ.j := by
  obtain ⟨K, hK, a, ha⟩ := hc γ
  have : IsEmpty K.str.Cells := ⟨fun δ => (hγ (K.cellMap δ)).not_gt (hK δ)⟩
  obtain ⟨e, he⟩ := K.exists_iso_of_isEmpty
  exact ⟨a ≫ e.inv, (Category.assoc _ _ _).trans
    ((congrArg (a ≫ ·) ((Iso.inv_comp_eq e).2 he.symm)).trans ha)⟩

end Cells

section Skeleta

/-- Below the dimension of all cells the skeleta are zero. -/
theorem _root_.ComplementaryLemmas.SkeletalFiltration.nonempty_isInitial {N : R.Mod}
    (F : SkeletalFiltration N) (n : ℤ) (h : ∀ γ : F.cells.Cells, n < (γ.i : ℤ)) :
    Nonempty (IsInitial (F.skeleton.obj n)) := by
  obtain ⟨K, hK, e, -⟩ := F.exists_isSkeleton n
  obtain ⟨e', -⟩ := hK.exists_iso h
  exact ⟨F.isInitial.ofIso (e' ≪≫ e)⟩

/-- Where all sphere modules have dimension at least `n`, the `n`-skeleta are zero. -/
theorem _root_.ComplementaryLemmas.SkeletalFiltration.nonempty_isInitial_of_le {N : R.Mod}
    (F : SkeletalFiltration N) (n : ℤ)
    (h : ∀ a : Σ q : ℤ, Σ S : IntSphereSpectrum.{u, v} (IndexingSet.univ : IndexingSet U) q,
      SmashWithSpace.{u, 0, v} S.spectrum (1 : unitInterval), n ≤ a.1) :
    Nonempty (IsInitial (F.skeleton.obj n)) :=
  F.nonempty_isInitial n fun γ => by
    obtain ⟨a, ha, -⟩ := F.exists_sphereCell γ
    have := h a
    omega

set_option backward.isDefEq.respectTransparency false in
/-- **Example.** The cofiber of the sphere module in its cone has a CW structure with one cell,
whose skeleta are zero below dimension `1` and the whole cofiber from there on. -/
theorem exists_skeletalFiltration_cofiber : ∃ F : SkeletalFiltration BasedSetModel.cofiber,
    (∀ n < 1, Nonempty (IsInitial (F.skeleton.obj n))) ∧ ∀ n, 1 ≤ n → IsIso (F.incl.app n) :=
  SkeletalFiltration.exists_isInitial_skeleton BasedSetModel.isInitialZero CellModuleSanity.cellZero
    CellModuleSanity.isPushout_cofiber

end Skeleta

/-- The cell structure of an initial module, without cells. -/
def RelCellStructure.ofIsInitial {N : R.Mod} (hN : IsInitial N) :
    RelCellStructure.{v} (fun _ : ℤ => 𝟙 N) (hN.to N) :=
  CellRounds.ofArrowIso (CellRounds.refl _ hN N)
    (Arrow.isoMk (Iso.refl N) (Iso.refl N) (hN.hom_ext _ _))

/-- It has no cells. -/
theorem RelCellStructure.isEmpty_cells_ofIsInitial {N : R.Mod} (hN : IsInitial N) :
    IsEmpty (ofIsInitial hN).Cells :=
  ⟨fun γ => PEmpty.elim γ.k⟩

/-- **Example.** An initial module is its own skeleton in every dimension. -/
def _root_.ComplementaryLemmas.SkeletalFiltration.ofIsInitial {N : R.Mod} (hN : IsInitial N) :
    SkeletalFiltration N where
  zero := N
  isInitial := hN
  sphere _ := N
  disc _ := N
  boundary _ := 𝟙 N
  cells := RelCellStructure.ofIsInitial hN
  exists_sphereCell γ := (RelCellStructure.isEmpty_cells_ofIsInitial hN).elim γ
  isCW γ := (RelCellStructure.isEmpty_cells_ofIsInitial hN).elim γ
  skeleton := (Functor.const ℤ).obj N
  incl := 𝟙 _
  exists_isSkeleton _ := ⟨{
      obj := N
      base := hN.to N
      str := RelCellStructure.ofIsInitial hN
      ι := 𝟙 N
      base_ι := Category.comp_id _
      cellMap := Function.Embedding.refl _
      cellMap_j := fun _ => rfl
      cellMap_i := fun _ => rfl
      cell_ι := fun γ => (RelCellStructure.isEmpty_cells_ofIsInitial hN).elim γ },
    fun γ => (RelCellStructure.isEmpty_cells_ofIsInitial hN).elim γ, Iso.refl N, rfl⟩

variable {P : ZerothPostnikovSection R}

section Homology

variable [HasCoequalizers 𝕃.Algebra] {E' : R.RightMod} {M : R.Mod} {Γ : CellApprox R M}
  (A : P.AtiyahHirzebruch E' M Γ)

/-- Column `p` vanishes when the skeleta `M^{p-1}` and `M^p` agree. -/
theorem isZero_homologyPage (r : ℤ) (hr : 1 ≤ r) (p q : ℤ)
    (hp : IsIso (A.filtration.skeleton.map (homOfLE (sub_one_lt p).le)))
    (V : (IndexingSet.univ : IndexingSet U)) (hV : 3 ≤ finrank ℝ V.1 + p + q) :
    IsZero ((A.ss.page r).X (p, q)) := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hV)
  refine A.pairs.obj.isZero_spectralSequence_page_X_of_isZero_H filtrationCore r hr (p, q) _ rfl
    (p - 1) p rfl rfl ?_
  have : IsIso ((A.filtration.skeleton ⋙ relativeSmash E' ⋙ 𝕃.forget).map
      (homOfLE (sub_one_lt p).le)) :=
    inferInstanceAs (IsIso ((relativeSmash E' ⋙ 𝕃.forget).map (A.filtration.skeleton.map _)))
  exact A.pairs.isZero_of_isIso (homOfLE (sub_one_lt p).le) _ V d (by
    change (d : ℤ) + 2 = finrank ℝ V.1 - (1 - p - q)
    omega)

end Homology

section Cohomology

variable [HasEqualizers 𝕃.Algebra] {E M : R.Mod} {Γ : CellApprox R M}
  (A : P.CohomologicalAtiyahHirzebruch E M Γ)

/-- Column `p` vanishes when the skeleta `M^{p-1}` and `M^p` agree. -/
theorem isZero_cohomologyPage (r : ℤ) (hr : 1 ≤ r) (p q : ℤ)
    (hp : IsIso (A.filtration.skeleton.map (homOfLE (sub_one_lt p).le)))
    (V : (IndexingSet.univ : IndexingSet U)) (hV : p + q + 2 ≤ finrank ℝ V.1) :
    IsZero ((A.ss.page r).X (p, q)) := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hV)
  refine A.pairs.obj.isZero_spectralSequence_page_X_of_isZero_H Tower.towerCore r hr (p, q) _ rfl
    (OrderDual.toDual p) (OrderDual.toDual (p - 1)) rfl rfl ?_
  have : IsIso (((orderDualEquivalence ℤ).functor ⋙ A.filtration.skeleton.op ⋙
      relativeFunction E ⋙ 𝕃.forget).map
        (homOfLE (OrderDual.toDual_le_toDual.2 (sub_one_lt p).le))) :=
    inferInstanceAs (IsIso ((relativeFunction E ⋙ 𝕃.forget).map
      (A.filtration.skeleton.map (homOfLE (sub_one_lt p).le)).op))
  exact A.pairs.isZero_of_isIso (homOfLE (OrderDual.toDual_le_toDual.2 (sub_one_lt p).le)) _ V d (by
    change (d : ℤ) + 2 = finrank ℝ V.1 - (p + q)
    omega)

end Cohomology

section Example

open SeparateSmash

variable (A : Type) [MonoidWithZero A] [TopologicalSpace A] [DiscreteTopology A]

/-- Over the universe `ℝ⁰` all levels have dimension `0`. -/
theorem finrank_univR0 (V : BasedSetModel.univR0) : finrank ℝ V.1 = 0 :=
  finrank_zero_of_subsingleton

/-- A discrete monoid with zero is its own zeroth Postnikov section. -/
def postnikovSelf : ZerothPostnikovSection (alg A) where
  connective n V h hn := by
    rw [finrank_univR0] at h
    omega
  hk := alg A
  π := 𝟙 _
  π_unit := Category.comp_id _
  π_mul := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Category.id_comp _).symm.trans (Category.id_comp _).symm
  isEM n V h hn := by
    refine ⟨Quotient.ind₂ fun a b => congrArg _ (Subtype.ext (ContinuousMap.ext fun t => ?_))⟩
    have hk : 0 < (n + finrank ℝ V.1).toNat := by
      rw [finrank_univR0] at h ⊢
      omega
    have h₀ : (0 : Fin (n + finrank ℝ V.1).toNat → unitInterval) ∈ Cube.boundary _ :=
      ⟨⟨0, hk⟩, .inl rfl⟩
    have key (c : GenLoop (Fin (n + finrank ℝ V.1).toNat) A 0) : c t = 0 :=
      (eq_of_totallyDisconnectedSpace c.1 t 0).trans (c.2 0 h₀)
    exact (key a).trans (key b).symm
  bijective_π₀ V h := SpectrumEquivalence.isWeakEquivalence_id _ V _ _

variable {A}

/-- The homotopy groups of spaces with one point are isomorphic. -/
def homotopyGroupIsoOfSubsingleton (X Y : Space) [Subsingleton (car X)] [Subsingleton (car Y)]
    (n m : ℤ) (V : BasedSetModel.univR0) (h : 0 ≤ n + finrank ℝ V.1) (h' : 0 ≤ m + finrank ℝ V.1) :
    HomotopyGroupIso X.A Y.A n m V h h' :=
  ⟨⟨fun _ => Quotient.mk'' GenLoop.const, fun _ => Quotient.mk'' GenLoop.const,
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩

/-- The coefficient module with one point. -/
def zeroCoeff : (postnikovSelf A).EMRightModule where
  obj := zeroRightMod A
  isEM _ V _ _ := subsingleton_homotopyGroup (zeroRightMod A).carrier V _ _

/-- **Example.** Over a discrete monoid with zero, the Atiyah–Hirzebruch spectral sequence of the
modules with one point. All its groups are zero. -/
def zeroAtiyahHirzebruch :
    (postnikovSelf A).AtiyahHirzebruch (zeroRightMod A) (zeroMod A) (zeroApprox A) where
  filtration := .ofIsInitial (isInitialZeroMod A)
  pairs := .ofIsIso fun _ =>
    inferInstanceAs (IsIso ((relativeSmash (zeroRightMod A) ⋙ idMonad.forget).map (𝟙 (zeroMod A))))
  coeff _ := zeroCoeff
  coeff_π₀ q V h h' := ⟨homotopyGroupIsoOfSubsingleton (zeroRightMod A).carrier
    (zeroRightMod A).carrier 0 q V h h'⟩
  coeff_linear ΓR q V h h' :=
    have : Subsingleton (car (zeroCoeff (A := A)).toRightMod.carrier) :=
      inferInstanceAs (Subsingleton PUnit)
    ⟨homotopyGroupIsoOfSubsingleton (relSmash zeroCoeff.toRightMod ΓR.obj)
      (relSmash (zeroRightMod A) ΓR.obj) 0 q V h h', fun _ _ => Subsingleton.elim _ _⟩
  e₂ p _ V h _ :=
    have : Subsingleton (Additive (ZerothPostnikovSection.ordinaryHomology zeroCoeff
        (zeroMod A) (zeroApprox A) p V h)) :=
      subsingleton_homotopyGroup (relSmash zeroCoeff.toRightMod (zeroMod A)) V _ _
    ⟨IsZero.iso (Abelian.SpectralObject.isZero_spectralSequence_page_X_of_isZero_H' _ _ _
      one_le_two _ (isZero_zero _)) (ModuleCat.isZero_of_subsingleton _)⟩

/-- The left coefficient module with one point. -/
def zeroLeftCoeff : (postnikovSelf A).EMModule where
  obj := zeroMod A
  isEM _ V _ _ := subsingleton_homotopyGroup (zeroMod A).obj.carrier V _ _

/-- **Example.** Over a discrete monoid with zero, the cohomological Atiyah–Hirzebruch spectral
sequence of the modules with one point. All its groups are zero. -/
def zeroCohomologicalAtiyahHirzebruch :
    (postnikovSelf A).CohomologicalAtiyahHirzebruch (zeroMod A) (zeroMod A) (zeroApprox A) where
  filtration := .ofIsInitial (isInitialZeroMod A)
  pairs := .ofIsIso fun _ =>
    inferInstanceAs (IsIso ((relativeFunction (zeroMod A) ⋙ idMonad.forget).map (𝟙 (zeroMod A)).op))
  coeff _ := zeroLeftCoeff
  coeff_π₀ q V h h' := ⟨homotopyGroupIsoOfSubsingleton (zeroMod A).obj.carrier
    (zeroMod A).obj.carrier 0 (-q) V h h'⟩
  coeff_linear ΓR q V h h' :=
    have : Subsingleton (car (zeroLeftCoeff (A := A)).toRModule.obj.carrier) :=
      inferInstanceAs (Subsingleton PUnit)
    ⟨homotopyGroupIsoOfSubsingleton ((alg A).functionSModule ΓR.obj zeroLeftCoeff.toRModule)
      ((alg A).functionSModule ΓR.obj (zeroMod A)) (-0) (-q) V h h',
      fun _ _ => Subsingleton.elim _ _⟩
  e₂ p _ V h _ :=
    have : Subsingleton (Additive (ZerothPostnikovSection.ordinaryCohomology zeroLeftCoeff
        (zeroMod A) (zeroApprox A) p V h)) :=
      subsingleton_homotopyGroup ((alg A).functionSModule (zeroMod A) zeroLeftCoeff.toRModule) V _ _
    ⟨IsZero.iso (Abelian.SpectralObject.isZero_spectralSequence_page_X_of_isZero_H' _ _ _
      one_le_two _ (isZero_zero _)) (ModuleCat.isZero_of_subsingleton _)⟩

end Example

end CoordinateFree.LSmashStructure.SAlgebra

end
