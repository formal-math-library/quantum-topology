/-
The chains of a drawn record and those of seamless surfaces.
-/
import Canon.BarNatan.MovieMap.Proofs.StepValues
import Canon.Bridge.Proofs.BarNatan.FlipDegree
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeComplex
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KhovanovChains
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MovieClasses
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ChangeRingDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Isomorphisms

/-!
# The chains of a drawn record and those of seamless surfaces

For a record with a frame and a comparison of the disoriented complex of its drawn code with the
formal bracket, the renaming of the states, the twist by the difference of the colourings, the
comparison and the identification of the chains of the two kinds of codes give an isomorphism
from the chains of seamless surfaces of the bracket of the record onto the chains of its
disoriented complex.  All of them have degree zero, so it respects quantum degrees.

## Main definitions

* `ClarkMorrisonWalker.recordChainsIso`: the isomorphism.

## Main results

* `ClarkMorrisonWalker.recordChainsIso_mem_homogeneousChains_iff`;
* `ClarkMorrisonWalker.labelledChain_mem_degreeFamily_iff`.
-/

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram Cob3l komToUndotted toKob khovanovBracket)
open Canon.BarNatan (UndottedCob)
open Canon.LinkHomology (KhovanovLabel twistHom)
open Canon.ClarkMorrisonWalker (UndottedDisorientedCob TautologicalModule DisorientedLocalCob
  FormalComparison plainFunctor plainDiscs mapMatrices gaussianUnitI)

namespace ClarkMorrisonWalker

/-- The entries of the inverse of a matrix with one isomorphism in each row. -/
theorem inv_apply_of_entries {C : Type*} [Category C] [Preadditive C] {M N : Mat_ C}
    {f : M ⟶ N} {g : N ⟶ M} (hfg : f ≫ g = 𝟙 M) (e : M.ι ≃ N.ι)
    (F : ∀ a, M.X a ≅ N.X (e a)) (hdiag : ∀ a, f a (e a) = (F a).hom)
    (hoff : ∀ a b, b ≠ e a → f a b = 0) (a p : M.ι) :
    g (e a) p = (F a).inv ≫ (𝟙 M : M ⟶ M) a p := by
  classical
  have h : (F a).hom ≫ g (e a) p = (𝟙 M : M ⟶ M) a p := by
    rw [← hdiag, ← congrFun (congrFun hfg a) p, Mat_.comp_apply,
      Finset.sum_eq_single (e a) (fun z _ hz => by rw [hoff a z hz, Limits.zero_comp])
        fun h => absurd (Finset.mem_univ _) h]
  rw [← h, Iso.inv_hom_id_assoc]

section degree

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The combinations of surfaces from the empty smoothing of one degree. -/
def degreeSpan (S : Canon.ClarkMorrisonWalker.DisorientedSmoothing) (k : ℤ) :
    Submodule R (TautologicalModule R ω S) :=
  Submodule.span R {z | ∃ f : Canon.ClarkMorrisonWalker.DisorientedSurface
    Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty S,
      f.degree = k ∧ z = DisorientedLocalCob.ofSurface f}

/-- The families of one degree. -/
def degreeFamily (M : Mat_ (UndottedDisorientedCob R ω)) (k : ℤ) :
    Submodule R (UndottedSum R ω M) :=
  Submodule.pi Set.univ fun p => degreeSpan R ω (M.X p).smoothing k

variable {R ω}

/-- Matrices of morphisms of Euler characteristic zero keep the degrees. -/
theorem undottedAct_mem_degreeFamily {M N : Mat_ (UndottedDisorientedCob R ω)} {x : M ⟶ N}
    (hx : ∀ p q, x p q ∈ UndottedDisorientedCob.ofEulerChar R ω 0 (M.X p) (N.X q)) {k : ℤ}
    {v : UndottedSum R ω M} (hv : v ∈ degreeFamily R ω M k) :
    undottedAct x v ∈ degreeFamily R ω N k := by
  refine Submodule.mem_pi.2 fun q _ => ?_
  rw [undottedAct_apply]
  exact sum_mem fun p _ => Canon.ClarkMorrisonWalker.comp_toDotted_mem (add_zero k)
    (Submodule.mem_pi.1 hv p trivial) (hx p q)

end degree

/-- The discs of a labelling have the degree of its labels. -/
theorem plainDiscs_single_mem (C : Type) [Fintype C] [DecidableEq C] (l : C → KhovanovLabel) :
    plainDiscs GaussianInt gaussianUnitI C (Pi.single l 1) ∈ degreeSpan GaussianInt gaussianUnitI
      (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles C) (∑ c, (l c).degree) := by
  rw [Canon.ClarkMorrisonWalker.plainDiscs_single]
  exact Submodule.subset_span ⟨_, (Canon.ClarkMorrisonWalker.degree_plainSurface
    (S := Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty)
    (T := Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles C) _).trans
      (Canon.BarNatan.degree_labelledDiscs _), rfl⟩

/-- **Labellings give the discs of a degree exactly when they have that degree.** -/
theorem plainDiscs_mem_degreeSpan_iff {C : Type} [Fintype C] [DecidableEq C]
    (w : (C → KhovanovLabel) → GaussianInt) (k : ℤ) :
    plainDiscs GaussianInt gaussianUnitI C w ∈ degreeSpan GaussianInt gaussianUnitI
        (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles C) k ↔
      ∀ l, w l ≠ 0 → ∑ c, (l c).degree = k := by
  classical
  have hsum : plainDiscs GaussianInt gaussianUnitI C w =
      ∑ l, w l • plainDiscs GaussianInt gaussianUnitI C (Pi.single l 1) := by
    conv_lhs => rw [← (Pi.basisFun GaussianInt _).sum_repr w, _root_.map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Pi.basisFun_repr, Pi.basisFun_apply, map_smul]
  obtain ⟨P, hP⟩ := Canon.ClarkMorrisonWalker.exists_degreePart (R := GaussianInt)
    (ω := gaussianUnitI) Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty
    (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles C) k
  have hpart : P (plainDiscs GaussianInt gaussianUnitI C w) = plainDiscs GaussianInt gaussianUnitI
      C fun l => if ∑ c, (l c).degree = k then w l else 0 := by
    rw [hsum, _root_.map_sum]
    conv_rhs => rw [← (Pi.basisFun GaussianInt _).sum_repr (fun l => ite _ _ _), _root_.map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Pi.basisFun_repr, Pi.basisFun_apply, map_smul,
      Canon.ClarkMorrisonWalker.degreePart_eq_ite hP (plainDiscs_single_mem C l)]
    split_ifs with h <;> simp
  constructor
  · intro h l hl
    by_contra hne
    have e := (Canon.ClarkMorrisonWalker.degreePart_eq_ite hP h).trans (if_pos rfl)
    have := congrFun ((bijective_plainDiscs C).1 (hpart.symm.trans e)) l
    rw [if_neg hne] at this
    exact hl this.symm
  · intro h
    rw [hsum]
    refine sum_mem fun l _ => ?_
    by_cases hl : w l = 0
    · rw [hl, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (h l hl ▸ plainDiscs_single_mem C l)

/-- **Two integral chains give a chain of a degree exactly when both have that degree.** -/
theorem labelledChain_mem_degreeFamily_iff (Ω : BarNatan.Kom (Mat_ (Cob3l 0))) (r k : ℤ)
    (a b : khovanovSum.obj (Ω.obj.X r)) :
    labelledChain _ a + (⟨0, 1⟩ : GaussianInt) • labelledChain _ b ∈
        degreeFamily GaussianInt gaussianUnitI
          (plainMat.obj (BarNatan.matToUndotted.obj (Ω.obj.X r))) k ↔
      a ∈ BarNatan.homogeneousChains Ω r k ∧ b ∈ BarNatan.homogeneousChains Ω r k := by
  classical
  let comp := fun (p : (Ω.obj.X r).ι) (u : khovanovSum.obj (Ω.obj.X r)) =>
    (Limits.biproduct.π (fun p =>
      (BarNatan.khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj ((Ω.obj.X r).X p)) p).hom u
  have hpart : ∀ u : (BarNatan.tqftComplex Ω).X r, u ∈ BarNatan.homogeneousChains Ω r k ↔
      ∀ p S, comp p u S ≠ 0 →
        (Cob3l.smoothing ((Ω.obj.X r).X p)).stateDegree S = k := fun u => by
    refine Submodule.mem_iInf _ |>.trans (forall_congr' fun p => ?_)
    exact Iff.rfl
  have hlab : ∀ p S, componentLabels (Ω.obj.X r) p a (BarNatan.stateLabelling _ S) +
      (⟨0, 1⟩ : GaussianInt) * componentLabels (Ω.obj.X r) p b (BarNatan.stateLabelling _ S) =
        ⟨comp p a S, comp p b S⟩ := fun p S => by
    refine Eq.trans ?_ (show ((comp p a S : ℤ) : GaussianInt) +
      (⟨0, 1⟩ : GaussianInt) * (comp p b S : ℤ) = _ by ext <;> simp)
    exact congrArg (fun T => ((comp p a T : ℤ) : GaussianInt) +
      (⟨0, 1⟩ : GaussianInt) * (comp p b T : ℤ))
        ((BarNatan.stateLabelling _).symm_apply_apply S)
  have key : ∀ p, (labelledChain _ a + (⟨0, 1⟩ : GaussianInt) • labelledChain _ b :
        plainChains.obj (BarNatan.matToUndotted.obj (Ω.obj.X r))) p ∈
      degreeSpan GaussianInt gaussianUnitI (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles
        (BarNatan.toUndotted.obj ((Ω.obj.X r).X p)).smoothing.Circle) k ↔
      ∀ S, (comp p a S ≠ 0 ∨ comp p b S ≠ 0) →
        (Cob3l.smoothing ((Ω.obj.X r).X p)).stateDegree S = k := fun p => by
    show plainDiscs GaussianInt gaussianUnitI _ (componentLabels _ p a) +
      (⟨0, 1⟩ : GaussianInt) •
        plainDiscs GaussianInt gaussianUnitI _ (componentLabels _ p b) ∈ _ ↔ _
    rw [← map_smul, ← map_add, plainDiscs_mem_degreeSpan_iff]
    refine Iff.trans (BarNatan.stateLabelling
      (Cob3l.smoothing ((Ω.obj.X r).X p))).forall_congr_right.symm ?_
    refine forall_congr' fun S => imp_congr ?_
      (Iff.of_eq (congrArg (· = k) (BarNatan.stateDegree_eq_sum_degree _ S).symm))
    show _ + (⟨0, 1⟩ : GaussianInt) * _ ≠ 0 ↔ _
    erw [hlab p S]
    rw [ne_eq, Zsqrtd.ext_iff, not_and_or]
    rfl
  refine Submodule.mem_pi.trans ⟨fun h => ?_, fun h p _ => (key p).2 fun S hS => ?_⟩
  · exact ⟨(hpart a).2 fun p S hS => (key p).1 (h p trivial) S (.inl hS),
      (hpart b).2 fun p S hS => (key p).1 (h p trivial) S (.inr hS)⟩
  · exact hS.elim ((hpart a).1 h.1 p S) ((hpart b).1 h.2 p S)

section record

variable (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)
  (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))

/-- The formal Khovanov complex of a record. -/
abbrev recordBracket : BarNatan.Kom (Mat_ (Cob3l 0)) :=
  (toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))

/-- The bracket of the drawn code over the integers. -/
abbrev drawnBracket : CochainComplex (Mat_ (UndottedCob ℤ 0)) ℤ :=
  (Canon.VirtualTangleDiagram.ofLinkDiagram (X.toCode.1.toLinkDiagram X.toCode.2)).bracket ℤ
    F.toDrawing.isPlanar_ofLinkDiagram

/-- The twist by where the two left colourings of a record with a frame differ. -/
abbrev frameTwist : drawnBracket X F ⟶ drawnBracket X F :=
  twistHom F.toDrawing.isPlanar_ofLinkDiagram _
    (X.isLeftColouring_leftColour.isPieceLabelling F.isLeftColouring_leftColour)

/-- The twist is its own inverse on chains. -/
theorem frameTwist_comp_self : frameTwist X F ≫ frameTwist X F = 𝟙 _ := by
  have hδ := X.isLeftColouring_leftColour.isPieceLabelling F.isLeftColouring_leftColour
  have h : (X.toCode.1.toLinkDiagram X.toCode.2).IsPieceLabelling fun p =>
      (X.leftColour p ^^ F.leftColour p) ^^ (X.leftColour p ^^ F.leftColour p) := by
    simp only [Bool.xor_self]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  refine (Canon.LinkHomology.twistHom_comp _ hδ hδ h).trans ?_
  simp only [Bool.xor_self]
  exact Canon.LinkHomology.twistHom_false _ _

/-- The bracket of a record as that of its drawn code, renamed and twisted. -/
def frameIso : komToUndotted.obj (recordBracket X so) ≅ drawnBracket X F :=
  X.bracketIso F.toDrawing.isPlanar_ofLinkDiagram (so X) ≪≫
    ⟨frameTwist X F, frameTwist X F, frameTwist_comp_self X F, frameTwist_comp_self X F⟩

/-- Up to homotopy and sign it is the twisted identification. -/
theorem toKobUpToSign_frameIso_hom :
    (Canon.BarNatan.toKobUpToSign ℤ).map (frameIso X F so).hom =
      (BarNatan.twistedIso so X F).hom :=
  Functor.map_comp _ _ _

theorem toKobUpToSign_frameIso_inv :
    (Canon.BarNatan.toKobUpToSign ℤ).map (frameIso X F so).inv =
      (BarNatan.twistedIso so X F).inv :=
  Functor.map_comp _ _ _

/-- The entries of a twist have degree zero. -/
theorem frameTwist_mem (r : ℤ) (p q : ((drawnBracket X F).X r).ι) :
    (frameTwist X F).f r p q ∈ UndottedCob.homDegree ℤ 0 _ _ := by
  refine Set.mem_of_eq_of_mem (Canon.LinkHomology.chainEntry_twistHom _ _ r p q) ?_
  unfold Canon.LinkHomology.twistMatrix
  split_ifs with h
  · obtain rfl : p = q := Subtype.ext h
    exact Canon.LinkHomology.twistEntry_mem_homDegree _ _ _
  · exact zero_mem _

/-- The entries of the renaming have degree zero. -/
theorem bracketIso_mem (hD : X.linkTangle.IsPlanar) (r : ℤ) :
    (∀ p q, (X.bracketIso hD (so X)).hom.f r p q ∈ UndottedCob.homDegree ℤ 0 _ _) ∧
      ∀ q p, (X.bracketIso hD (so X)).inv.f r q p ∈ UndottedCob.homDegree ℤ 0 _ _ := by
  classical
  constructor
  · intro p q
    by_cases h : q = X.columnEquiv (so X) r p
    · subst h
      rw [X.bracketIso_hom_f hD (so X) r p]
      exact (Canon.BarNatan.relabelIso_mem_homDegree _ _).1
    · rw [X.bracketIso_hom_f_ne hD (so X) r p q h]
      exact zero_mem _
  · intro q p
    obtain ⟨a, rfl⟩ := (X.columnEquiv (so X) r).surjective q
    refine Set.mem_of_eq_of_mem (inv_apply_of_entries (f := (X.bracketIso hD (so X)).hom.f r)
      (g := (X.bracketIso hD (so X)).inv.f r)
      (congrArg (fun φ => HomologicalComplex.Hom.f φ r) (X.bracketIso hD (so X)).hom_inv_id)
      (X.columnEquiv (so X) r) (fun a => X.smoothingIso hD _)
      (fun a => X.bracketIso_hom_f hD (so X) r a)
      (fun a b hb => X.bracketIso_hom_f_ne hD (so X) r a b hb) a p) ?_
    refine zero_add (0 : ℤ) ▸ UndottedCob.comp_mem_homDegree
      (Canon.BarNatan.relabelIso_mem_homDegree _ _).2 ?_
    by_cases hp : a = p
    · subst hp
      exact Set.mem_of_eq_of_mem (Mat_.id_apply_self ((X.undottedBracket (so X)).X r) a)
        (UndottedCob.id_mem_homDegree _)
    · exact Set.mem_of_eq_of_mem (Mat_.id_apply_of_ne _ _ _ hp) (zero_mem _)

/-- An integral matrix of degree zero is one of Euler characteristic zero. -/
theorem plainMat_map_mem {M N : Mat_ (UndottedCob ℤ 0)} {x : M ⟶ N}
    (hx : ∀ p q, x p q ∈ UndottedCob.homDegree ℤ 0 (M.X p) (N.X q)) (p : (plainMat.obj M).ι)
    (q : (plainMat.obj N).ι) :
    plainMat.map x p q ∈ UndottedDisorientedCob.ofEulerChar GaussianInt gaussianUnitI 0 _ _ :=
  Canon.ClarkMorrisonWalker.plainFunctor_map_mem_ofEulerChar
    (UndottedCob.changeRing_map_mem_homDegree (Int.castRingHom GaussianInt) (hx p q))

/-- Both directions of the identification of the brackets keep degrees. -/
theorem frameIso_keeps (r k : ℤ) :
    (∀ v, v ∈ degreeFamily GaussianInt gaussianUnitI _ k →
      undottedAct (plainMat.map ((frameIso X F so).hom.f r)) v ∈
        degreeFamily GaussianInt gaussianUnitI _ k) ∧
    ∀ v, v ∈ degreeFamily GaussianInt gaussianUnitI _ k →
      undottedAct (plainMat.map ((frameIso X F so).inv.f r)) v ∈
        degreeFamily GaussianInt gaussianUnitI _ k := by
  have hb := bracketIso_mem X so F.toDrawing.isPlanar_ofLinkDiagram r
  have ht := fun p q => frameTwist_mem X F r p q
  constructor
  · intro v hv
    have := undottedAct_mem_degreeFamily (plainMat_map_mem ht)
      (undottedAct_mem_degreeFamily (plainMat_map_mem hb.1) hv)
    exact Set.mem_of_eq_of_mem (congr($(plainChains.map_comp _ _).hom v)) this
  · intro v hv
    have := undottedAct_mem_degreeFamily (plainMat_map_mem hb.2)
      (undottedAct_mem_degreeFamily (plainMat_map_mem ht) hv)
    exact Set.mem_of_eq_of_mem (congr($(plainChains.map_comp _ _).hom v)) this

variable (κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI)
    F.toDrawing.isPlanar_ofLinkDiagram)

/-- The disoriented complex of the drawn code. -/
abbrev drawnComplex :=
  Canon.ClarkMorrisonWalker.disorientedComplex (X.toCode.1.toLinkDiagram X.toCode.2)
    (Canon.ClarkMorrisonWalker.isSquareZero (R := GaussianInt) (ω := gaussianUnitI) _)

/-- The chains of the drawn code. -/
abbrev drawnChains : CochainComplex (ModuleCat.{1} GaussianInt) ℤ :=
  ((undottedSum GaussianInt gaussianUnitI).mapHomologicalComplex _).obj (drawnComplex X)

/-- The comparison on chains. -/
def comparisonIso :
    (plainChains.mapHomologicalComplex _).obj (drawnBracket X F) ≅ drawnChains X :=
  ((undottedSum GaussianInt gaussianUnitI).mapHomologicalComplex _).mapIso
    (((mapMatrices (plainFunctor GaussianInt gaussianUnitI)).mapHomologicalComplex _).mapIso
      ((Canon.VirtualTangleDiagram.ofLinkDiagram
        (X.toCode.1.toLinkDiagram X.toCode.2)).changeRingIso (Int.castRingHom GaussianInt)
          F.toDrawing.isPlanar_ofLinkDiagram) ≪≫
      κ.complexIso (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt gaussianUnitI _))

/-- The comparison on chains is that of the code, forwards. -/
theorem comparisonIso_hom_f (r : ℤ) : (comparisonIso X F κ).hom.f r =
    (undottedSum GaussianInt gaussianUnitI).map
      ((κ.complexIso (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt gaussianUnitI _)).hom.f
        r) :=
  congrArg (undottedSum GaussianInt gaussianUnitI).map
    ((congrArg (· ≫ _) ((mapMatrices _).map_id _)).trans (Category.id_comp _))

/-- The comparison on chains is that of the code, backwards. -/
theorem comparisonIso_inv_f (r : ℤ) : (comparisonIso X F κ).inv.f r =
    (undottedSum GaussianInt gaussianUnitI).map
      ((κ.complexIso (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt gaussianUnitI _)).inv.f
        r) :=
  congrArg (undottedSum GaussianInt gaussianUnitI).map
    ((congrArg (_ ≫ ·) ((mapMatrices _).map_id _)).trans (Category.comp_id _))

/-- The comparison on chains keeps degrees both ways. -/
theorem comparisonIso_keeps (r k : ℤ) :
    (∀ v, v ∈ degreeFamily GaussianInt gaussianUnitI _ k →
      (comparisonIso X F κ).hom.f r v ∈
        degreeFamily GaussianInt gaussianUnitI ((drawnComplex X).X r) k) ∧
    ∀ v, v ∈ degreeFamily GaussianInt gaussianUnitI ((drawnComplex X).X r) k →
      (comparisonIso X F κ).inv.f r v ∈ degreeFamily GaussianInt gaussianUnitI _ k := by
  classical
  constructor <;> intro v hv
  · rw [comparisonIso_hom_f]
    refine undottedAct_mem_degreeFamily (fun B B' => ?_) hv
    by_cases hB : B = B'
    · subst hB
      exact Set.mem_of_eq_of_mem (Mat_.diagonal_self
        (fun B : Canon.ClarkMorrisonWalker.StateLayer
          (X.toCode.1.toLinkDiagram X.toCode.2) r => (κ.iso B.1).hom) B) (κ.hom_mem B.1)
    · exact Set.mem_of_eq_of_mem (Mat_.diagonal_of_ne
        (fun B : Canon.ClarkMorrisonWalker.StateLayer
          (X.toCode.1.toLinkDiagram X.toCode.2) r => (κ.iso B.1).hom) hB) (zero_mem _)
  · rw [comparisonIso_inv_f]
    refine undottedAct_mem_degreeFamily (fun B B' => ?_) hv
    by_cases hB : B = B'
    · subst hB
      exact Set.mem_of_eq_of_mem (Mat_.diagonal_self
        (fun B : Canon.ClarkMorrisonWalker.StateLayer
          (X.toCode.1.toLinkDiagram X.toCode.2) r => (κ.iso B.1).inv) B) (κ.inv_mem B.1)
    · exact Set.mem_of_eq_of_mem (Mat_.diagonal_of_ne
        (fun B : Canon.ClarkMorrisonWalker.StateLayer
          (X.toCode.1.toLinkDiagram X.toCode.2) r => (κ.iso B.1).inv) hB) (zero_mem _)

/-- The chains of a record as those of its drawn code. -/
def recordToDrawn : (khChains GaussianInt gaussianI).obj
    (recordComplex GaussianInt gaussianI X) ≅ drawnChains X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => (statesEquiv (M := (recordComplex GaussianInt gaussianI X).X r)
      (X.toCode.1.layerEquiv X.toCode.2 r)
      fun p => X.toCode.1.codeChain X.toCode.2 GaussianInt gaussianI p.1).toModuleIso)
    fun r r' (hr : r + 1 = r') => ModuleCat.hom_ext (LinearMap.ext fun v => by
      refine Eq.trans ?_ ((X.toCode.1.isChainComparison_disorientedComplex X.toCode.2).map_chainsD r
          r' v hr).symm
      subst hr
      show undottedAct ((drawnComplex X).d r (r + 1)) _ =
        Canon.ClarkMorrisonWalker.khDifferential GaussianInt gaussianUnitI
          (X.toCode.1.toLinkDiagram X.toCode.2) r (r + 1) _
      rw [Canon.ClarkMorrisonWalker.disorientedComplex_d]
      rfl)

/-- **The chains of seamless surfaces of the bracket of a record are those of its disoriented
complex.** -/
def recordChainsIso : plainComplex (recordBracket X so) ≅
    (khChains GaussianInt gaussianI).obj (recordComplex GaussianInt gaussianI X) :=
  (plainChains.mapHomologicalComplex _).mapIso (frameIso X F so) ≪≫ comparisonIso X F κ ≪≫
    (recordToDrawn X).symm

/-- The shifts of the states of one height. -/
theorem stateShift_layer (r : ℤ) (B : Canon.ClarkMorrisonWalker.StateLayer
      (X.toCode.1.toLinkDiagram X.toCode.2) r) :
    Canon.ClarkMorrisonWalker.stateShift (X.toCode.1.toLinkDiagram X.toCode.2) B.1 =
      r + X.numPositive - X.numNegative := by
  have hB := B.2
  have hn : (X.toCode.1.toLinkDiagram X.toCode.2).numNegative = X.numNegative :=
    X.numNegative_linkTangle
  have hc : (X.toCode.1.toLinkDiagram X.toCode.2).numCrossings = X.numCrossings := rfl
  have hp : X.numPositive + X.numNegative = X.numCrossings := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin X.numCrossings))) fun c => X.sign c = 1
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine Eq.trans ?_ h
    unfold OrientedTangleDiagram.numPositive OrientedTangleDiagram.numNegative
    congr 1
    refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
    rw [OrientedTangleDiagram.sign]
    split_ifs <;> decide
  rw [Canon.ClarkMorrisonWalker.stateShift_eq_card]
  omega

/-- **The isomorphism respects quantum degrees.** -/
theorem recordChainsIso_mem_homogeneousChains_iff (r j : ℤ)
    (v : (plainComplex (recordBracket X so)).X r) :
    (recordChainsIso X F so κ).hom.f r v ∈ homogeneousChains
        ((recordComplex GaussianInt gaussianI X).X r)
        (fun p => X.toCode.1.stateShift X.toCode.2 p.1) j ↔
      v ∈ degreeFamily GaussianInt gaussianUnitI _ (j - (r + X.numPositive - X.numNegative)) := by
  set k := j - (r + X.numPositive - X.numNegative)
  have hk : ∀ z : Canon.ClarkMorrisonWalker.KhChains GaussianInt gaussianUnitI
      (X.toCode.1.toLinkDiagram X.toCode.2) r,
      z ∈ Canon.ClarkMorrisonWalker.khDegree GaussianInt gaussianUnitI
          (X.toCode.1.toLinkDiagram X.toCode.2) r j ↔
        (z : UndottedSum GaussianInt gaussianUnitI ((drawnComplex X).X r)) ∈
          degreeFamily GaussianInt gaussianUnitI ((drawnComplex X).X r) k := fun z => by
    refine Submodule.mem_pi.trans (Iff.trans ?_ Submodule.mem_pi.symm)
    refine forall₂_congr fun B _ => Iff.of_eq (congrArg (z B ∈ ·) ?_)
    refine congrArg (Submodule.span GaussianInt) (Set.ext fun w => exists_congr fun f =>
      and_congr_left fun _ => ?_)
    rw [stateShift_layer X r B]
    exact eq_sub_iff_add_eq.symm
  let Ψ := statesEquiv (M := (recordComplex GaussianInt gaussianI X).X r)
      (X.toCode.1.layerEquiv X.toCode.2 r)
      fun p => X.toCode.1.codeChain X.toCode.2 GaussianInt gaussianI p.1
  let u := (comparisonIso X F κ).hom.f r
    (((plainChains.mapHomologicalComplex _).map (frameIso X F so).hom).f r v)
  show Ψ.symm u ∈ _ ↔ _
  refine Iff.trans ?_ ((hk u).trans ?_)
  · refine Iff.trans ⟨fun h => ⟨Ψ.symm u, h, Ψ.apply_symm_apply u⟩, fun ⟨w, hw, e⟩ =>
      Set.mem_of_eq_of_mem ((congrArg Ψ.symm e.symm).trans (Ψ.symm_apply_apply w)) hw⟩
      (Iff.of_eq (congrArg (u ∈ ·)
      ((X.toCode.1.isChainComparison_disorientedComplex X.toCode.2).map_homogeneousChains
        r j)))
  constructor
  · intro h
    have h₁ := (frameIso_keeps X F so r k).2 _ ((comparisonIso_keeps X F κ r k).2 _ h)
    refine Set.mem_of_eq_of_mem ?_ h₁
    have e : (comparisonIso X F κ).inv.f r u =
        ((plainChains.mapHomologicalComplex _).map (frameIso X F so).hom).f r v :=
      congr($((comparisonIso X F κ).hom_inv_id).f r
        (((plainChains.mapHomologicalComplex _).map (frameIso X F so).hom).f r v))
    rw [e]
    exact (congr($(((plainChains.mapHomologicalComplex _).mapIso
      (frameIso X F so)).hom_inv_id).f r v)).symm
  · intro h
    exact (comparisonIso_keeps X F κ r k).1 _ ((frameIso_keeps X F so r k).1 _ h)

end record

end ClarkMorrisonWalker

end
