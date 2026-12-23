/-
The homotopy equivalences of degree zero between two Khovanov complexes, by their entries.
-/
import Canon.BarNatan.MovieEntry
import Canon.Lemmas.BarNatan.BracketReorder
import Canon.Lemmas.BarNatan.Cob3DegreePart
import Canon.Lemmas.BarNatan.CubeEntries
import Canon.Lemmas.BarNatan.KhovanovBracketHom
import Canon.Lemmas.BarNatan.MovieLocal

/-!
# Homotopy equivalences of degree zero between Khovanov complexes

The entries that make up a `BarNatan.LocalEquiv` of two oriented tangle diagrams are those of a
homotopy equivalence between their Khovanov complexes, in the category of complexes of shifted
smoothings, where all chain maps and homotopies have degree `0`; and every such homotopy
equivalence has entries of this kind, for one `LocalEquiv` only
(`BarNatan.LocalEquiv.exists_equiv_khovanovComplex_hom`).

A homotopy equivalence without regard to degrees is one of degree `0` as soon as its entries are
of degree `0`: the parts of degree `0` of an inverse and of the homotopies are again an inverse
and homotopies (`BarNatan.isIso_quotient_map_khovanovBracketHom_iff`).
-/

open CategoryTheory

namespace BarNatan

namespace ShiftedSmoothing

variable {k : ℕ} {M M' M'' : Mat_ (Cob3l k)} {a b c : ℤ}

/-- The matrix of smoothings beneath a matrix of shifted smoothings: the degree shifts are
forgotten. -/
def unshiftMat (D : shiftObj M a ⟶ shiftObj M' b) : M ⟶ M' :=
  fun i j => (D i j).1

variable (a b) in
/-- The **part of degree `0`** of a matrix of morphisms between formal direct sums of smoothings
that are shifted by `a` and by `b`. -/
noncomputable def degPartMat (f : M ⟶ M') : shiftObj M a ⟶ shiftObj M' b :=
  fun i j => ⟨Cob3l.degPart (a - b) (f i j), Cob3l.degPart_mem _ _⟩

/-- Forgetting the degree shifts respects composition. -/
theorem unshiftMat_comp (D : shiftObj M a ⟶ shiftObj M' b) (E : shiftObj M' b ⟶ shiftObj M'' c) :
    unshiftMat (D ≫ E) = unshiftMat D ≫ unshiftMat E := by
  funext i j
  exact AddSubgroup.val_finsetSum _ _ _

/-- Forgetting the degree shifts respects identities. -/
theorem unshiftMat_id : unshiftMat (𝟙 (shiftObj M a)) = 𝟙 M := by
  funext i j
  change ((𝟙 (shiftObj M a) : _ ⟶ _) i j).1 = (𝟙 M : _ ⟶ _) i j
  by_cases h : i = j
  · subst h
    exact (congrArg Subtype.val (Mat_.id_apply_self (shiftObj M a) i)).trans
      (Mat_.id_apply_self M i).symm
  · exact (congrArg Subtype.val (Mat_.id_apply_of_ne (shiftObj M a) i j h)).trans
      (Mat_.id_apply_of_ne M i j h).symm

/-- A matrix of degree `0` is its part of degree `0`. -/
theorem degPartMat_unshiftMat (D : shiftObj M a ⟶ shiftObj M' b) :
    degPartMat a b (unshiftMat D) = D := by
  funext i j
  exact Subtype.ext (Cob3l.degPart_of_mem (D i j).2)

/-- Parts of degree `0` are additive. -/
theorem degPartMat_add (f g : M ⟶ M') :
    degPartMat a b (f + g) = degPartMat a b f + degPartMat a b g := by
  funext i j
  exact Subtype.ext (map_add _ _ _)

/-- The part of degree `0` of zero. -/
theorem degPartMat_zero : degPartMat a b (0 : M ⟶ M') = 0 := by
  funext i j
  exact Subtype.ext (map_zero _)

/-- Taking parts of degree `0` commutes with composition on the right with a matrix of
degree `0`. -/
theorem degPartMat_comp_unshiftMat (f : M ⟶ M') (D : shiftObj M' b ⟶ shiftObj M'' c) :
    degPartMat a c (f ≫ unshiftMat D) = degPartMat a b f ≫ D := by
  funext i j
  refine Subtype.ext (Eq.trans ?_ (AddSubgroup.val_finsetSum _ _ _).symm)
  refine (map_sum (Cob3l.degPart (a - c)) (fun l => f i l ≫ (D l j).1) Finset.univ).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  have h : Cob3l.degPart (a - b + (b - c)) (f i l ≫ (D l j).1) =
      Cob3l.degPart (a - b) (f i l) ≫ (D l j).1 := Cob3l.degPart_comp (f i l) (D l j).2 (a - b)
  rwa [sub_add_sub_cancel] at h

/-- Taking parts of degree `0` commutes with composition on the left with a matrix of
degree `0`. -/
theorem degPartMat_unshiftMat_comp (D : shiftObj M a ⟶ shiftObj M' b) (f : M' ⟶ M'') :
    degPartMat a c (unshiftMat D ≫ f) = D ≫ degPartMat b c f := by
  funext i j
  refine Subtype.ext (Eq.trans ?_ (AddSubgroup.val_finsetSum _ _ _).symm)
  refine (map_sum (Cob3l.degPart (a - c)) (fun l => (D i l).1 ≫ f l j) Finset.univ).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  have h : Cob3l.degPart (a - b + (b - c)) ((D i l).1 ≫ f l j) =
      (D i l).1 ≫ Cob3l.degPart (b - c) (f l j) := Cob3l.comp_degPart (D i l).2 (f l j) (b - c)
  rwa [sub_add_sub_cancel] at h

variable {K K' : CochainComplex (Mat_ (Cob3l k)) ℤ} {m m' : ℤ → ℤ}
  {hK : ∀ r a b, K.d r (r + 1) a b ∈ Cob3l.homogeneous ((K.X r).X a).smoothing
    ((K.X (r + 1)).X b).smoothing (m r - m (r + 1))}
  {hK' : ∀ r a b, K'.d r (r + 1) a b ∈ Cob3l.homogeneous ((K'.X r).X a).smoothing
    ((K'.X (r + 1)).X b).smoothing (m' r - m' (r + 1))}

/-- The differentials beneath those of a shifted complex are those of the complex. -/
theorem unshiftMat_shiftComplex_d {r r' : ℤ} (h : r + 1 = r') :
    unshiftMat ((shiftComplex K m hK).d r r') = K.d r r' := by
  subst h
  have hd : (shiftComplex K m hK).d r (r + 1) = fun a b => ⟨K.d r (r + 1) a b, hK r a b⟩ := by
    exact CochainComplex.of_d (fun r => shiftObj (K.X r) (m r))
      (fun r a b => ⟨K.d r (r + 1) a b, hK r a b⟩) r
  exact congrArg unshiftMat hd

variable (m m' hK hK') in
/-- The **part of degree `0`** of a chain map between two complexes of smoothings whose chain
objects are shifted: the chain map of shifted complexes whose entries are the homogeneous parts
of the entries. -/
noncomputable def degPartHom (f : K ⟶ K') : shiftComplex K m hK ⟶ shiftComplex K' m' hK' where
  f r := degPartMat (m r) (m' r) (f.f r)
  comm' r r' h := by
    have h₁ := degPartMat_comp_unshiftMat (a := m r) (f.f r) ((shiftComplex K' m' hK').d r r')
    have h₂ := degPartMat_unshiftMat_comp (c := m' r') ((shiftComplex K m hK).d r r') (f.f r')
    rw [unshiftMat_shiftComplex_d h] at h₁ h₂
    exact h₁.symm.trans ((congrArg (degPartMat (m r) (m' r')) (f.comm r r')).trans h₂)

/-- The parts of degree `0` of two homotopic chain maps are homotopic. -/
theorem nonempty_homotopy_degPartHom {f g : K ⟶ K'} (H : Homotopy f g) :
    Nonempty (Homotopy (degPartHom m m' hK hK' f) (degPartHom m m' hK hK' g)) := by
  let hom (i j : ℤ) : (shiftComplex K m hK).X i ⟶ (shiftComplex K' m' hK').X j :=
    degPartMat (m i) (m' j) (H.hom i j)
  refine ⟨⟨hom, fun i j h => (congrArg (degPartMat (m i) (m' j)) (H.zero i j h)).trans
    degPartMat_zero, fun i => ?_⟩⟩
  have h1 : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
  have h2 : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
  have h := H.comm i
  rw [dNext_eq _ h1, prevD_eq _ h2] at h
  rw [dNext_eq hom h1, prevD_eq hom h2]
  have e₁ := degPartMat_unshiftMat_comp (c := m' i) ((shiftComplex K m hK).d i (i + 1))
    (H.hom (i + 1) i)
  have e₂ := degPartMat_comp_unshiftMat (a := m i) (H.hom i (i - 1))
    ((shiftComplex K' m' hK').d (i - 1) i)
  rw [unshiftMat_shiftComplex_d h1] at e₁
  rw [unshiftMat_shiftComplex_d h2] at e₂
  refine (congrArg (degPartMat (m i) (m' i)) h).trans ((degPartMat_add _ _).trans ?_)
  exact congrArg₂ (· + ·) ((degPartMat_add _ _).trans (congrArg₂ (· + ·) e₁ e₂)) rfl

/-- The chain maps beneath two homotopic chain maps of degree `0` are homotopic. -/
theorem nonempty_homotopy_unshiftHom {f g : shiftComplex K m hK ⟶ shiftComplex K' m' hK'}
    (H : Homotopy f g) : Nonempty (Homotopy (unshiftHom f) (unshiftHom g)) := by
  let hom (i j : ℤ) : K.X i ⟶ K'.X j :=
    unshiftMat (a := m i) (b := m' j) (H.hom i j)
  refine ⟨⟨hom, fun i j h => congrArg unshiftMat (H.zero i j h), fun i => ?_⟩⟩
  have h1 : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
  have h2 : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
  have h := H.comm i
  rw [dNext_eq _ h1, prevD_eq _ h2] at h
  rw [dNext_eq hom h1, prevD_eq hom h2]
  refine (congrArg (unshiftMat (a := m i) (b := m' i)) h).trans ?_
  refine congrArg₂ (fun x y : K.X i ⟶ K'.X i => x + y + (unshiftHom g).f i) ?_ ?_
  · exact (unshiftMat_comp _ _).trans
      (congrArg (· ≫ hom (i + 1) i) (unshiftMat_shiftComplex_d (hK := hK) h1))
  · exact (unshiftMat_comp _ _).trans
      (congrArg (hom i (i - 1) ≫ ·) (unshiftMat_shiftComplex_d (hK := hK') h2))

/-- **A chain map of degree `0` is a homotopy equivalence in degree `0`** as soon as it is one
without regard to degrees. -/
theorem exists_homotopy_degPartHom {f : shiftComplex K m hK ⟶ shiftComplex K' m' hK'} {g : K' ⟶ K}
    (H : Homotopy (unshiftHom f ≫ g) (𝟙 K)) (H' : Homotopy (g ≫ unshiftHom f) (𝟙 K')) :
    ∃ g' : shiftComplex K' m' hK' ⟶ shiftComplex K m hK,
      Nonempty (Homotopy (f ≫ g') (𝟙 _)) ∧ Nonempty (Homotopy (g' ≫ f) (𝟙 _)) := by
  refine ⟨degPartHom m' m hK' hK g, ?_, ?_⟩
  · obtain ⟨h⟩ := nonempty_homotopy_degPartHom (m := m) (m' := m) (hK := hK) (hK' := hK) H
    refine ⟨(Homotopy.ofEq ?_).trans (h.trans (Homotopy.ofEq ?_))⟩
    · ext r : 1
      exact (degPartMat_unshiftMat_comp (a := m r) (b := m' r) (f.f r) (g.f r)).symm
    · ext r : 1
      exact (congrArg (degPartMat (m r) (m r)) unshiftMat_id.symm).trans (degPartMat_unshiftMat _)
  · obtain ⟨h⟩ := nonempty_homotopy_degPartHom (m := m') (m' := m') (hK := hK') (hK' := hK') H'
    refine ⟨(Homotopy.ofEq ?_).trans (h.trans (Homotopy.ofEq ?_))⟩
    · ext r : 1
      exact (degPartMat_comp_unshiftMat (b := m r) (c := m' r) (g.f r) (f.f r)).symm
    · ext r : 1
      exact (congrArg (degPartMat (m' r) (m' r)) unshiftMat_id.symm).trans
        (degPartMat_unshiftMat _)

/-- The chain map beneath a homotopy equivalence of degree `0` is a homotopy equivalence. -/
theorem exists_homotopy_unshiftHom {f : shiftComplex K m hK ⟶ shiftComplex K' m' hK'}
    {g : shiftComplex K' m' hK' ⟶ shiftComplex K m hK}
    (H : Homotopy (f ≫ g) (𝟙 _)) (H' : Homotopy (g ≫ f) (𝟙 _)) :
    Nonempty (Homotopy (unshiftHom f ≫ unshiftHom g) (𝟙 K)) ∧
      Nonempty (Homotopy (unshiftHom g ≫ unshiftHom f) (𝟙 K')) := by
  obtain ⟨h⟩ := nonempty_homotopy_unshiftHom H
  obtain ⟨h'⟩ := nonempty_homotopy_unshiftHom H'
  refine ⟨⟨(Homotopy.ofEq ?_).trans (h.trans (Homotopy.ofEq ?_))⟩,
    ⟨(Homotopy.ofEq ?_).trans (h'.trans (Homotopy.ofEq ?_))⟩⟩
  · ext r : 1
    exact (unshiftMat_comp (a := m r) (b := m' r) (c := m r) (f.f r) (g.f r)).symm
  · ext r : 1
    exact unshiftMat_id
  · ext r : 1
    exact (unshiftMat_comp (a := m' r) (b := m r) (c := m' r) (g.f r) (f.f r)).symm
  · ext r : 1
    exact unshiftMat_id

end ShiftedSmoothing

section Bracket

universe v u

/-- A chain map is a homotopy equivalence exactly when it has an inverse up to homotopy. -/
theorem KomH.isIso_quotient_map_iff {C : Type u} [Category.{v} C] [Preadditive C] {K L : Kom C}
    (f : K ⟶ L) : IsIso ((KomH.quotient C).map f) ↔
      ∃ g : L.obj ⟶ K.obj, Nonempty (Homotopy (f.hom ≫ g) (𝟙 K.obj)) ∧
        Nonempty (Homotopy (g ≫ f.hom) (𝟙 L.obj)) := by
  constructor
  · rintro ⟨g', hg₁, hg₂⟩
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.full_functor (Kom.homotopic C)).map_surjective
      (X := L) (Y := K) g'
    exact ⟨g.hom, (KomH.quotient_map_eq_iff (f ≫ g) (𝟙 K)).1 (by
      rw [Functor.map_comp, (KomH.quotient C).map_id]
      exact hg₁), (KomH.quotient_map_eq_iff (g ≫ f) (𝟙 L)).1 (by
      rw [Functor.map_comp, (KomH.quotient C).map_id]
      exact hg₂)⟩
  · rintro ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩
    exact KomH.isIso_quotient_map f (ObjectProperty.homMk g) h₁ h₂

variable {s : List Bool} {X Y : OrientedTangleDiagram s} {lo : LinearOrder X.Crossing}
  {so : LinearOrder X.State} {lo' : LinearOrder Y.Crossing} {so' : LinearOrder Y.State}

/-- A morphism between two Khovanov complexes is a homotopy equivalence, the chain maps and
homotopies being of degree `0`, exactly when the chain map between the brackets beneath it is a
homotopy equivalence without regard to degrees. -/
theorem isIso_quotient_map_khovanovBracketHom_iff
    (φ : khovanovComplex X lo so ⟶ khovanovComplex Y lo' so') :
    IsIso ((KomH.quotient _).map (khovanovBracketHom φ)) ↔ IsIso ((KomH.quotient _).map φ) := by
  rw [KomH.isIso_quotient_map_iff, KomH.isIso_quotient_map_iff]
  constructor
  · rintro ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩
    exact ShiftedSmoothing.exists_homotopy_degPartHom h₁ h₂
  · rintro ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩
    exact ⟨_, ShiftedSmoothing.exists_homotopy_unshiftHom h₁ h₂⟩

/-- The chain map with the entries `m` between two brackets is the matrix of its entries in every
degree. -/
theorem bracketMap_hom_f_eq_cubeMatrix {X Y : OrientedTangleDiagram s} (so : LinearOrder X.State)
    (so' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hm : IsChainMap X Y m) (j : ℤ) :
    (bracketMap X Y so so' m hm).hom.f j = cubeMatrix m so X.numNegative j so' Y.numNegative j :=
  (bracketMap_hom_f X Y so so' m hm j).trans ((Category.id_comp _).trans (Category.comp_id _))

open Classical in
/-- **Every chain map between two brackets is given by its entries**, which vanish between states
of different homological degrees. -/
theorem exists_bracketMap_eq {X Y : OrientedTangleDiagram s} {so : LinearOrder X.State}
    {so' : LinearOrder Y.State}
    (f : (toKob s.length).obj (khovanovBracket X inferInstance so) ⟶
      (toKob s.length).obj (khovanovBracket Y inferInstance so')) :
    ∃ (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
      (hm : IsChainMap X Y m), bracketMap X Y so so' m hm = f ∧
        ∀ a a', (cubeHeight a : ℤ) - X.numNegative ≠ cubeHeight a' - Y.numNegative →
          m a a' = 0 := by
  let φ := eqToHom (toKob_obj_khovanovBracket_obj X inferInstance so).symm ≫ f.hom ≫
    eqToHom (toKob_obj_khovanovBracket_obj Y inferInstance so')
  have hφ (j : ℤ) : φ.f j = f.hom.f j := by
    change (eqToHom _ ≫ f.hom ≫ eqToHom _ : _ ⟶ _).f j = _
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f,
      HomologicalComplex.eqToHom_f]
    exact (Category.id_comp _).trans (Category.comp_id _)
  obtain ⟨m, hm⟩ := exists_cubeMatrix_eq (X := fun a => Cob3l.of (X.smoothing a))
    (Y := fun a => Cob3l.of (Y.smoothing a)) so X.numNegative so' Y.numNegative (fun j => j)
    fun j => φ.f j
  have hm' (j : ℤ) : φ.f j = cubeMatrix (fun a a' =>
      if (cubeHeight a : ℤ) - X.numNegative = cubeHeight a' - Y.numNegative then m a a' else 0)
      so X.numNegative j so' Y.numNegative j := (hm j).trans (cubeMatrix_congr fun a ha a' ha' => by
    rw [mem_cubeLayer_iff] at ha ha'
    rw [if_pos (by omega)])
  refine ⟨_, fun j a ha a' ha' => comm_of_cubeMatrix_eq φ _ hm' j ha ha', ?_,
    fun a a' h => if_neg h⟩
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun j => ?_)
  exact (bracketMap_hom_f_eq_cubeMatrix so so' _ _ j).trans ((hm' j).symm.trans (hφ j))

/-- The entry of the chain map with the entries `m` between two states of the same homological
degree is the entry of `m`. -/
theorem eq_of_bracketMap_eq {X Y : OrientedTangleDiagram s} {so : LinearOrder X.State}
    {so' : LinearOrder Y.State}
    {m m' : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    {hm : IsChainMap X Y m} {hm' : IsChainMap X Y m'}
    (h : bracketMap X Y so so' m hm = bracketMap X Y so so' m' hm') {a : X.State} {a' : Y.State}
    (ha : (cubeHeight a : ℤ) - X.numNegative = cubeHeight a' - Y.numNegative) :
    m a a' = m' a a' := by
  have h' : cubeMatrix m so X.numNegative ((cubeHeight a : ℤ) - X.numNegative) so' Y.numNegative
      ((cubeHeight a : ℤ) - X.numNegative) = cubeMatrix m' so X.numNegative _ so' Y.numNegative _ :=
    (bracketMap_hom_f_eq_cubeMatrix so so' m hm _).symm.trans
      ((congrArg (fun f => f.hom.f ((cubeHeight a : ℤ) - X.numNegative)) h).trans
        (bracketMap_hom_f_eq_cubeMatrix so so' m' hm' _))
  exact eq_of_cubeMatrix_eq h' ((mem_cubeLayer_iff _ _ _).2 (by ring))
    ((mem_cubeLayer_iff _ _ _).2 (by rw [ha]; ring))

/-- The entries of a `LocalEquiv` are determined by the chain map between the brackets. -/
theorem LocalEquiv.eq_of_bracketMap_eq {L L' : OrientedTangleDiagram s} {so : LinearOrder L.State}
    {so' : LinearOrder L'.State} {E E' : LocalEquiv L L'}
    (h : bracketMap L L' so so' E.entry E.comm = bracketMap L L' so so' E'.entry E'.comm) :
    E = E' := by
  have h' : E.entry = E'.entry := by
    funext a a'
    by_cases ha : (cubeHeight a : ℤ) - L.numNegative = cubeHeight a' - L'.numNegative
    · exact BarNatan.eq_of_bracketMap_eq h ha
    · rw [E.support a a' ha, E'.support a a' ha]
  cases E
  cases E'
  cases h'
  rfl

/-- The entries of the chain map of a `LocalEquiv` have degree `0` between the shifted
smoothings. -/
theorem LocalEquiv.bracketMap_f_mem_homogeneous {L L' : OrientedTangleDiagram s}
    (E : LocalEquiv L L') (so : LinearOrder L.State) (so' : LinearOrder L'.State) (r : ℤ)
    (a : (((toKob s.length).obj (khovanovBracket L inferInstance so)).obj.X r).ι)
    (b : (((toKob s.length).obj (khovanovBracket L' inferInstance so')).obj.X r).ι) :
    (bracketMap L L' so so' E.entry E.comm).hom.f r a b ∈ Cob3l.homogeneous _ _
      (r + L.numPositive - L.numNegative - (r + L'.numPositive - L'.numNegative)) := by
  rw [bracketMap_hom_f_eq_cubeMatrix]
  have h := E.degree (cubeVertex so L.numNegative r a) (cubeVertex so' L'.numNegative r b)
  have ha := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so L.numNegative r a)
  have hb := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so' L'.numNegative r b)
  have hd : LocalEquiv.grade L (cubeVertex so L.numNegative r a) -
      LocalEquiv.grade L' (cubeVertex so' L'.numNegative r b) =
      r + L.numPositive - L.numNegative - (r + L'.numPositive - L'.numNegative) := by
    unfold LocalEquiv.grade
    rw [ha, hb]
    ring
  exact hd ▸ h

/-- The entries of a morphism of Khovanov complexes have degree `0` between the shifted
smoothings. -/
theorem mem_homogeneous_of_bracketMap_eq {L L' : OrientedTangleDiagram s}
    {so : LinearOrder L.State} {so' : LinearOrder L'.State}
    (f : khovanovComplex L inferInstance so ⟶ khovanovComplex L' inferInstance so')
    {m : ∀ (a : L.State) (a' : L'.State), Cob3l.of (L.smoothing a) ⟶ Cob3l.of (L'.smoothing a')}
    {hm : IsChainMap L L' m} (hf : bracketMap L L' so so' m hm = khovanovBracketHom f) {r : ℤ}
    {a : L.State} (ha : a ∈ cubeLayer L.Crossing L.numNegative r) {a' : L'.State}
    (ha' : a' ∈ cubeLayer L'.Crossing L'.numNegative r) :
    m a a' ∈ Cob3l.homogeneous (L.smoothing a) (L'.smoothing a')
      (r + L.numPositive - L.numNegative - (r + L'.numPositive - L'.numNegative)) := by
  obtain ⟨p, rfl⟩ := exists_cubeVertex_eq so L.numNegative r a ha
  obtain ⟨p', rfl⟩ := exists_cubeVertex_eq so' L'.numNegative r a' ha'
  have h := (bracketMap_hom_f_eq_cubeMatrix so so' m hm r).symm.trans
    (congrArg (fun φ => φ.hom.f r) hf)
  have h' : m (cubeVertex so L.numNegative r p) (cubeVertex so' L'.numNegative r p') =
    (f.hom.f r p p').1 := congrFun (congrFun h p) p'
  rw [h']
  exact (f.hom.f r p p').2

/-- **A `LocalEquiv` is a homotopy equivalence of degree `0`.**  The homotopy equivalences
between the Khovanov complexes of two oriented tangle diagrams, all chain maps and homotopies
being of degree `0`, correspond one to one to the `LocalEquiv`s of the two diagrams: the chain
map between the brackets beneath such a homotopy equivalence has the entries of the
`LocalEquiv`.  The states of the two diagrams may be listed in any orders. -/
theorem LocalEquiv.exists_equiv_khovanovComplex_hom (L L' : OrientedTangleDiagram s)
    (so : LinearOrder L.State) (so' : LinearOrder L'.State) :
    ∃ Φ : LocalEquiv L L' ≃
        {f : khovanovComplex L inferInstance so ⟶ khovanovComplex L' inferInstance so' //
          IsIso ((KomH.quotient (Mat_ (ShiftedSmoothing s.length))).map f)},
      ∀ E, khovanovBracketHom (Φ E).1 = bracketMap L L' so so' E.entry E.comm := by
  have h₁ (E : LocalEquiv L L') :
      ∃ f : khovanovComplex L inferInstance so ⟶ khovanovComplex L' inferInstance so',
        khovanovBracketHom f = bracketMap L L' so so' E.entry E.comm := by
    refine ⟨ObjectProperty.homMk (ShiftedSmoothing.degPartHom _ _ _ _
      (bracketMap L L' so so' E.entry E.comm).hom), ObjectProperty.hom_ext _
        (HomologicalComplex.hom_ext _ _ fun r => ?_)⟩
    funext a b
    exact Cob3l.degPart_of_mem (E.bracketMap_f_mem_homogeneous so so' r a b)
  choose φ hφ using h₁
  have hi (E : LocalEquiv L L') :
      IsIso ((KomH.quotient (Mat_ (ShiftedSmoothing s.length))).map (φ E)) :=
    (isIso_quotient_map_khovanovBracketHom_iff _).1 (hφ E ▸ E.isEquiv so so')
  refine ⟨Equiv.ofBijective (fun E => ⟨φ E, hi E⟩) ⟨fun E E' h => ?_, fun f => ?_⟩, hφ⟩
  · exact LocalEquiv.eq_of_bracketMap_eq (so := so) (so' := so') ((hφ E).symm.trans
      ((congrArg (fun f => khovanovBracketHom f.1) h).trans (hφ E')))
  · obtain ⟨m, hm, hf, hs⟩ := exists_bracketMap_eq (khovanovBracketHom f.1)
    refine ⟨⟨m, hm, fun a a' => ?_, hs, fun so₁ so₁' => ?_⟩,
      Subtype.ext (khovanovBracketHom_injective ((hφ _).trans hf))⟩
    · by_cases ha : (cubeHeight a : ℤ) - L.numNegative = cubeHeight a' - L'.numNegative
      · have h := mem_homogeneous_of_bracketMap_eq f.1 hf (r := (cubeHeight a : ℤ) - L.numNegative)
          ((mem_cubeLayer_iff _ _ _).2 (by ring)) ((mem_cubeLayer_iff _ _ _).2 (by rw [ha]; ring))
        convert h using 2
        unfold LocalEquiv.grade
        omega
      · rw [hs a a' ha]
        exact zero_mem _
    · have h := (isIso_quotient_map_khovanovBracketHom_iff f.1).2 f.2
      rw [← hf] at h
      rw [bracketMap_reorder so so₁ so' so₁' m hm, Functor.map_comp, Functor.map_comp]
      infer_instance

end Bracket

end BarNatan
