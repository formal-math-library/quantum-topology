import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CutCounitInvariant
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.FamilyComparison
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.FamilyMaps

/-!
# Components of pairs along a chain of families

A family in a first diagram is compared with one in a last diagram through a map `s` of diagrams,
a map `ι` of parameters, a map `a` of parameters and a map `u` of diagrams.  When restriction
along `u` is a weak equivalence onto chosen components and evaluation at the last family is one,
evaluation at the first family is a weak equivalence onto corresponding components, and a counit
at a cut of a disc joined to the compared parameters is read off the corresponding theory.

## Main definitions

* `CobordismProgram.Oriented.FamilyChain`: the comparison and its weak equivalences.
* `CobordismProgram.Oriented.FamilyChain.classes`: the corresponding components.

## Main results

* `CobordismProgram.Oriented.FamilyChain.liftsTo_evalFamily`
* `CobordismProgram.Oriented.FamilyChain.isCounitCut_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord
open CobordismLow.Local (Index)
open CobordismProgram.Noncompact (LiftsTo liftsTo_comp_iff)

noncomputable section

namespace CobordismProgram.Oriented

variable {K K₀ O : SSet.{0}} {F U Y : Index 2 ⥤ SSet.{0}}
  (d : (Functor.const (Ends × UnitalArrowShape)).obj K ⟶ unitalCellIndex ⋙ F)
  (dO : (Functor.const (Ends × UnitalArrowShape)).obj O ⟶ unitalCellIndex ⋙ Y)
  (G : Index 2 ⥤ SSet.{0}) (s : F ⟶ U) (u : Y ⟶ U) (ι : K₀ ⟶ K) (a : K₀ ⟶ O)

/-- The moved family on the compared parameters. -/
abbrev comparedFamily : (Functor.const (Ends × UnitalArrowShape)).obj K₀ ⟶ unitalCellIndex ⋙ U :=
  (Functor.const _).map ι ≫ pushFamily d s

/-- The families agree on the compared parameters, and the maps induce weak equivalences. -/
structure FamilyChain : Prop where
  /-- The levels of the target are Kan complexes. -/
  kan : ∀ e, SSet.KanComplex (G.obj e)
  /-- The families agree. -/
  fac : (Functor.const (Ends × UnitalArrowShape)).map a ≫ pushFamily dO u = comparedFamily d s ι
  /-- Theories are unchanged along the first map. -/
  theories_s : HigherCat.IsWeakEquivalence (coherentNat.precomp s G)
  /-- So are theories on objects and 1-morphisms. -/
  low_s : HigherCat.IsWeakEquivalence
    (coherentNat.precomp (Functor.whiskerLeft lowIndex s) (lowIndex ⋙ G))
  /-- Theories on objects and 1-morphisms are unchanged along the second map. -/
  low_u : HigherCat.IsWeakEquivalence
    (coherentNat.precomp (Functor.whiskerLeft lowIndex u) (lowIndex ⋙ G))
  /-- The compared parameters have the type of the first ones. -/
  params_ι : HigherCat.IsWeakEquivalence ι
  /-- They have the type of the last ones. -/
  params_a : HigherCat.IsWeakEquivalence a
  /-- Evaluation at the last family is a weak equivalence. -/
  eval : HigherCat.IsWeakEquivalence (evalFamily dO G)

omit a in
/-- The first family and the moved one. -/
theorem isFamilyMap_push {L : SSet.{0}} {A B : Index 2 ⥤ SSet.{0}}
    (d : (Functor.const (Ends × UnitalArrowShape)).obj L ⟶ unitalCellIndex ⋙ A) (f : A ⟶ B) :
    IsFamilyMap (𝟙 L) f d (pushFamily d f) := by
  rw [IsFamilyMap, CategoryTheory.Functor.map_id, Category.id_comp]

omit dO u a in
/-- The compared family and the moved one. -/
theorem isFamilyMap_compared :
    IsFamilyMap ι (𝟙 U) (comparedFamily d s ι) (pushFamily d s) := by
  exact ((congrArg (comparedFamily d s ι ≫ ·) (Functor.whiskerLeft_id' _)).trans
    (Category.comp_id _)).symm

variable {d dO G s u ι a} (h : FamilyChain d dO G s u ι a)

include h in
/-- The compared family and the last one. -/
theorem FamilyChain.isFamilyMap_fac :
    IsFamilyMap a (𝟙 U) (comparedFamily d s ι) (pushFamily dO u) := by
  rw [IsFamilyMap, h.fac]
  exact ((congrArg (comparedFamily d s ι ≫ ·) (Functor.whiskerLeft_id' _)).trans
    (Category.comp_id _)).symm

namespace FamilyChain

/-- From the moved family to the first. -/
abbrev first : discLifts (pushFamily d s) G ⟶ discLifts d G :=
  discMap (isFamilyMap_push d s) G

/-- From the moved family to the compared parameters. -/
abbrev restrict : discLifts (pushFamily d s) G ⟶ discLifts (comparedFamily d s ι) G :=
  discMap (isFamilyMap_compared d s ι) G

include h in
/-- From the moved last family to the compared parameters. -/
abbrev compare : discLifts (pushFamily dO u) G ⟶ discLifts (comparedFamily d s ι) G :=
  discMap h.isFamilyMap_fac G

/-- From the moved last family to the last. -/
abbrev last : discLifts (pushFamily dO u) G ⟶ discLifts dO G :=
  discMap (isFamilyMap_push dO u) G

include h in
/-- The maps of the chain are weak equivalences. -/
theorem isWeakEquivalences :
    Canon.IsWeakEquivalence (first (d := d) (G := G) (s := s)) ∧
    Canon.IsWeakEquivalence (restrict (d := d) (G := G) (s := s) (ι := ι)) ∧
    Canon.IsWeakEquivalence h.compare ∧
    Canon.IsWeakEquivalence (last (dO := dO) (G := G) (u := u)) := by
  have hid : ∀ L : SSet.{0}, HigherCat.IsWeakEquivalence (𝟙 L) := fun _ ↦
    isWeakEquivalence_of_isIso _
  have hidU : HigherCat.IsWeakEquivalence
      (coherentNat.precomp (Functor.whiskerLeft lowIndex (𝟙 U)) (lowIndex ⋙ G)) := by
    rw [Functor.whiskerLeft_id', coherentNat.precomp_id]
    exact hid _
  simp only [HigherCat.Bridge.isWeakEquivalence_iff]
  exact ⟨isWeakEquivalence_discMap _ h.kan (hid K) h.low_s,
    isWeakEquivalence_discMap _ h.kan h.params_ι hidU,
    isWeakEquivalence_discMap _ h.kan h.params_a hidU,
    isWeakEquivalence_discMap _ h.kan (hid O) h.low_u⟩

variable (W : Set (SSet.π₀ (coherentNat Y G)))

include h in
/-- The components of pairs over the first family corresponding to components of theories. -/
def classes : Set (SSet.π₀ (discLifts d G)) :=
  SSet.mapπ₀ first '' (SSet.mapπ₀ (restrict (ι := ι)) ⁻¹' (SSet.mapπ₀ h.compare ''
    (SSet.mapπ₀ (last (dO := dO) (u := u)) ⁻¹' (SSet.mapπ₀ (evalFamily dO G) '' W))))

include h in
/-- **Evaluation at the first family is a weak equivalence onto the corresponding components.** -/
theorem liftsTo_evalFamily (hW : LiftsTo W (coherentNat.precomp u G)) :
    LiftsTo (h.classes W) (evalFamily d G) := by
  obtain ⟨hfirst, hrestrict, hcompare, hlast⟩ := h.isWeakEquivalences
  have hK := fun {L : SSet.{0}} {A : Index 2 ⥤ SSet.{0}}
    (d : (Functor.const (Ends × UnitalArrowShape)).obj L ⟶ unitalCellIndex ⋙ A) ↦
      kanComplex_discLifts (d := d) h.kan
  have := hK d
  have := hK dO
  have := hK (pushFamily dO u)
  have := hK (pushFamily d s)
  have := hK (comparedFamily d s ι)
  have := HigherCat.Bridge.kanComplex_coherentNat (G := G) Y h.kan
  have h₁ := hW.postcomp ((HigherCat.Bridge.isWeakEquivalence_iff _).2 h.eval)
  rw [precomp_evalFamily_discMap (isFamilyMap_push dO u) G] at h₁
  have h₂ := (liftsTo_preimage hlast h₁).postcomp hcompare
  rw [← precomp_evalFamily_discMap h.isFamilyMap_fac G, coherentNat.precomp_id,
    Category.id_comp] at h₂
  have h₃ : LiftsTo (SSet.mapπ₀ h.compare '' (SSet.mapπ₀ last ⁻¹'
      (SSet.mapπ₀ (evalFamily dO G) '' W)))
      (evalFamily (pushFamily d s) G ≫ restrict (ι := ι)) := by
    rw [← precomp_evalFamily_discMap (isFamilyMap_compared d s ι) G, coherentNat.precomp_id,
      Category.id_comp]
    exact h₂
  have h₄ := (liftsTo_preimage hrestrict h₃).postcomp hfirst
  rw [← precomp_evalFamily_discMap (isFamilyMap_push d s) G, liftsTo_comp_iff
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 h.theories_s)] at h₄
  exact h₄

include h in
/-- **Every pair over the first family corresponds to a theory on the last diagram.** -/
theorem exists_theory (y : (discLifts d G) _⦋0⦌) :
    ∃ (y₁ : (discLifts (pushFamily d s) G) _⦋0⦌) (yO : (discLifts (pushFamily dO u) G) _⦋0⦌)
      (Z : (coherentNat Y G) _⦋0⦌),
      SSet.π₀.mk (first.app _ y₁) = SSet.π₀.mk y ∧
        SSet.π₀.mk (h.compare.app _ yO) = SSet.π₀.mk ((restrict (ι := ι)).app _ y₁) ∧
          SSet.π₀.mk ((evalFamily dO G).app _ Z) = SSet.π₀.mk (last.app _ yO) ∧
            (SSet.π₀.mk y ∈ h.classes W ↔ SSet.π₀.mk Z ∈ W) := by
  obtain ⟨hfirst, hrestrict, hcompare, hlast⟩ := h.isWeakEquivalences
  have he := ((HigherCat.Bridge.isWeakEquivalence_iff _).2 h.eval).bijective_mapπ₀
  obtain ⟨c₁, hc₁⟩ := hfirst.bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨y₁, rfl⟩ := SSet.π₀.mk_surjective c₁
  obtain ⟨cO, hcO⟩ := hcompare.bijective_mapπ₀.2 (SSet.mapπ₀ (restrict (ι := ι)) (SSet.π₀.mk y₁))
  obtain ⟨yO, rfl⟩ := SSet.π₀.mk_surjective cO
  obtain ⟨cZ, hcZ⟩ := he.2 (SSet.mapπ₀ (last (dO := dO) (u := u)) (SSet.π₀.mk yO))
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective cZ
  refine ⟨y₁, yO, Z, hc₁, ?_, ?_, ?_⟩
  · rw [← SSet.mapπ₀_mk h.compare, ← SSet.mapπ₀_mk (restrict (ι := ι))]
    exact hcO
  · rw [← SSet.mapπ₀_mk (evalFamily dO G), ← SSet.mapπ₀_mk (last (dO := dO) (u := u))]
    exact hcZ
  · rw [classes, ← hc₁, hfirst.bijective_mapπ₀.1.mem_set_image, Set.mem_preimage, ← hcO,
      hcompare.bijective_mapπ₀.1.mem_set_image, Set.mem_preimage, ← hcZ, he.1.mem_set_image]

end FamilyChain

section Cut

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {d : (Functor.const (Ends × UnitalArrowShape)).obj K ⟶ unitalCellIndex ⋙ F}
  {dO : (Functor.const (Ends × UnitalArrowShape)).obj O ⟶ unitalCellIndex ⋙ Y}
  {s : F ⟶ U} {u : Y ⟶ U} {ι : K₀ ⟶ K} {a : K₀ ⟶ O}

/-- **A counit at a cut is read off the corresponding theory**, when the disc is joined to a
compared parameter by a family in the last diagram and the cut lifts there. -/
theorem FamilyChain.isCounitCut_iff (h : FamilyChain d dO (Functor.uncurry.obj C) s u ι a)
    (hC : IsSymmetricMonoidalComplete C)
    {y : (discLifts d (Functor.uncurry.obj C)) _⦋0⦌}
    {y₁ : (discLifts (pushFamily d s) (Functor.uncurry.obj C)) _⦋0⦌}
    {yO : (discLifts (pushFamily dO u) (Functor.uncurry.obj C)) _⦋0⦌}
    {Z : (coherentNat Y (Functor.uncurry.obj C)) _⦋0⦌}
    (h₁ : SSet.π₀.mk (FamilyChain.first.app _ y₁) = SSet.π₀.mk y)
    (hO : SSet.π₀.mk (h.compare.app _ yO) =
      SSet.π₀.mk ((FamilyChain.restrict (ι := ι)).app _ y₁))
    (hZ : SSet.π₀.mk ((evalFamily dO (Functor.uncurry.obj C)).app _ Z) =
      SSet.π₀.mk (FamilyChain.last.app _ yO))
    {P L : SSet.{0}} (e : P ⟶ L) (he : HigherCat.IsWeakEquivalence e) (γ : L ⟶ K)
    (dt : (Functor.const (Ends × UnitalArrowShape)).obj L ⟶ unitalCellIndex ⋙ Y)
    (hγ : IsFamilyMap γ u dt (pushFamily d s)) (k₀ : P ⟶ K₀) (hk₀ : k₀ ≫ ι = e ≫ γ)
    (hend : (Functor.const (Ends × UnitalArrowShape)).map (k₀ ≫ a) ≫ dO =
      (Functor.const _).map e ≫ dt)
    (l : L _⦋0⦌) {T : (F.obj (lowIndex.obj cutIndex)) _⦋0⦌}
    {T' : (Y.obj (lowIndex.obj cutIndex)) _⦋0⦌}
    (hface : (F.map (lowIndex.map cutToArrow)).app _ T =
      ((familyFace d 0).app ⟨(1, none), Or.inl rfl⟩).app _ (γ.app _ l))
    (hface' : (Y.map (lowIndex.map cutToArrow)).app _ T' =
      ((familyFace dt 0).app ⟨(1, none), Or.inl rfl⟩).app _ l)
    (hT : (s.app _).app _ T = (u.app _).app _ T') :
    IsCounitCut d C y (γ.app _ l) T ↔
      IsCounitCut dt C ((evalFamily dt (Functor.uncurry.obj C)).app _ Z) l T' := by
  let G := Functor.uncurry.obj C
  rw [← isCounitCut_iff_of_π₀_eq T (γ.app _ l) hC hface h₁, isCounitCut_discMap, NatTrans.id_app,
    ConcreteCategory.id_apply, hT, ← isCounitCut_discMap hγ]
  refine isCounitCut_iff_of_π₀_eq T' l hC hface' ?_
  let de : (Functor.const (Ends × UnitalArrowShape)).obj P ⟶ unitalCellIndex ⋙ Y :=
    (Functor.const _).map e ≫ dt
  have me : IsFamilyMap e (𝟙 Y) de dt := by
    rw [IsFamilyMap, pushFamily, Functor.whiskerLeft_id']
    exact (Category.comp_id _).symm
  have mo : IsFamilyMap (k₀ ≫ a) (𝟙 Y) de dO := by
    rw [IsFamilyMap, pushFamily, Functor.whiskerLeft_id', hend]
    exact (Category.comp_id _).symm
  have mk : IsFamilyMap k₀ u de (comparedFamily d s ι) := by
    rw [IsFamilyMap, comparedFamily, ← Category.assoc, ← Functor.map_comp, hk₀, Functor.map_comp,
      Category.assoc, hγ]
    exact (Category.assoc _ _ _).symm
  have hbij := ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_discMap me
    (G := G) h.kan he (by
      rw [Functor.whiskerLeft_id', coherentNat.precomp_id]
      exact isWeakEquivalence_of_isIso _))).bijective_mapπ₀
  refine hbij.1 ?_
  calc SSet.mapπ₀ (discMap me G) (SSet.π₀.mk ((discMap hγ G).app _ y₁))
      = SSet.π₀.mk ((discMap hγ G ≫ discMap me G).app _ y₁) := rfl
    _ = SSet.π₀.mk ((discMap (isFamilyMap_compared d s ι) G ≫ discMap mk G).app _ y₁) := by
      rw [discMap_comp, discMap_comp]
      congr 4
      simp [hk₀]
    _ = SSet.mapπ₀ (discMap mk G) (SSet.π₀.mk ((FamilyChain.restrict (ι := ι)).app _ y₁)) := rfl
    _ = SSet.mapπ₀ (discMap mk G) (SSet.π₀.mk (h.compare.app _ yO)) := by rw [hO]
    _ = SSet.π₀.mk ((h.compare ≫ discMap mk G).app _ yO) := rfl
    _ = SSet.π₀.mk ((FamilyChain.last ≫ discMap mo G).app _ yO) := by
      rw [discMap_comp, discMap_comp]
      congr 4
    _ = SSet.mapπ₀ (discMap mo G) (SSet.π₀.mk (FamilyChain.last.app _ yO)) := rfl
    _ = SSet.π₀.mk ((evalFamily dO G ≫ discMap mo G).app _ Z) := by rw [← hZ]; rfl
    _ = SSet.π₀.mk ((evalFamily dt G ≫ discMap me G).app _ Z) := by
      rw [← precomp_evalFamily_discMap mo G, ← precomp_evalFamily_discMap me G]
    _ = _ := rfl

end Cut

end CobordismProgram.Oriented

end
