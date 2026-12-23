import Canon.Bridge.Proofs.InfinityCat.BarContraction.SectionRestriction
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.FacePairing
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarMap
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeFunctorValues
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors

/-!
# The section of free objects in a bar construction

Let `σ₀` be the section of the bar construction with the regular module, with entries `b` and
the unit, and `L` the free linear functor at `c` into `C`.  Then `σ₀` followed by the map of bar
constructions of `L` has entries `b` in `B` and `c` in `C`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
proof of Theorem 4.7.

## Main results

* `InfinityCat.functorBar.areNaturallyEquivalent_freeSection_fst`,
  `InfinityCat.functorBar.areNaturallyEquivalent_freeSection_snd`: the two entries.
* `InfinityCat.functorBar.exists_areNaturallyEquivalent_freeSection_barEnds`: the pair of ends.
* `InfinityCat.functorBar.isEquivalence_freeSection_fstColours`,
  `InfinityCat.functorBar.nonempty_iso_freeSection_sndColours`: the colours in homotopy
  categories.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat.functorBar


/-- An edge with a degenerate value is an identity in the homotopy category. -/
private theorem homMk_toTruncated_of_eq_id {Y : SSet.{u}} {a b y : Y _⦋0⦌} (d : Edge a b)
    (h : d.edge = (Edge.id y).edge) :
    ∃ (ha : a = y) (hb : b = y), HomotopyCategory.homMk d.toTruncated =
      eqToHom (congrArg (fun z => HomotopyCategory.mk (V := (truncation 2).obj Y) z)
        (ha.trans hb.symm)) := by
  obtain rfl : a = y := d.src_eq.symm.trans ((congrArg _ h).trans (Edge.id y).src_eq)
  obtain rfl : b = a := d.tgt_eq.symm.trans ((congrArg _ h).trans (Edge.id a).tgt_eq)
  obtain rfl : d = Edge.id b := Edge.ext h
  exact ⟨rfl, rfl, HomotopyCategory.homMk_id _⟩

/-- A constant map induces a constant functor of homotopy categories. -/
theorem nonempty_iso_mapHomotopyCategory_const {X Y : SSet.{u}} [Quasicategory X] (y : Y _⦋0⦌) :
    Nonempty (mapHomotopyCategory ((truncation 2).map (SSet.const y : X ⟶ Y)) ≅
      (Functor.const _).obj (HomotopyCategory.mk y)) := by
  refine ⟨NatIso.ofComponents (fun x => eqToIso (congrArg
    (fun z => HomotopyCategory.mk (V := (truncation 2).obj Y) z)
      (SSet.const_app_vertex y x.as.as))) fun {x x'} φ => ?_⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
  obtain ⟨ha, hb, he⟩ := homMk_toTruncated_of_eq_id (e.map (SSet.const y : X ⟶ Y)) (y := y) (by
    change Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = Y.σ 0 y
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => Y.map g.op y) (Subsingleton.elim _ _))
  refine (congrArg (· ≫ _) he).trans ?_
  exact (eqToHom_trans _ (congrArg
    (fun z => HomotopyCategory.mk (V := (truncation 2).obj Y) z) hb)).trans
      (Category.comp_id _).symm

/-- Composition with a pair whose second component is constant. -/
private theorem comp_lift_const {K X Y W Z : SSet.{u}} (a : K ⟶ X) (b : X ⟶ Y) (w : W _⦋0⦌)
    (T : Y ⊗ W ⟶ Z) : a ≫ lift b (SSet.const w) ≫ T = lift (a ≫ b) (SSet.const w) ≫ T := by
  rw [← Category.assoc, comp_lift, comp_const]

section

variable {A B C U : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C}
  {L : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor qC g}
  (hL : IsLinearFunctor p (leftModuleOfFunctor.toAlgebra p (𝟙 A))
    (leftModuleOfFunctor.toAlgebra qC g) L)
  (σ₀ : U ⟶ fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
    (leftModuleOfFunctor.toAlgebra p (𝟙 A))) (NDelta.pt fun _ => ⦋0⦌))

/-- The section followed by the map of bar constructions of a linear functor. -/
noncomputable abbrev freeSection : U ⟶ fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
    (leftModuleOfFunctor.toAlgebra qC g)) (NDelta.pt fun _ => ⦋0⦌) :=
  σ₀ ≫ fibreMap (barMap (rightModuleOfFunctor.toAlgebra qB f) L hL.1)
    (barMap_barToBase L hL.1) _

/-- The section in the whole bar construction. -/
theorem freeSection_ι : freeSection hL σ₀ ≫ (fibre _ _).ι =
    σ₀ ≫ (fibre _ _).ι ≫ barMap (rightModuleOfFunctor.toAlgebra qB f) L hL.1 :=
  (Category.assoc _ _ _).trans (congrArg (σ₀ ≫ ·) (Subcomplex.lift_ι _ _))

/-- The ends of the section followed by the map of bar constructions. -/
theorem freeSection_barEnds : freeSection hL σ₀ ≫ barEnds p
      (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g) =
    σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ (𝟙 _ ⊗ₘ hL.underlying) :=
  (Category.assoc _ _ _).trans (congrArg (σ₀ ≫ ·) (fibreMap_barMap_barEnds hL))

variable {σ₀} (hgp : g ≫ qC = p)

/-- **The entry in `B` of the section of free objects is the given object.** -/
theorem areNaturallyEquivalent_freeSection_fst {W : SSet.{u}}
    {e : U ⟶ W} {m : (tensoredUnderlying p (rightModuleOfFunctor.toAlgebra qB f) : SSet.{u}) ⟶ W}
    (hfst : AreNaturallyEquivalent (σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ fst _ _ ≫ m) e) :
    AreNaturallyEquivalent (freeSection hL σ₀ ≫ fibreFst p f g _ ≫ m) e := by
  refine (congrArg (AreNaturallyEquivalent · e) ?_).mpr hfst
  have h := congrArg (· ≫ fst _ _ ≫ m) (freeSection_barEnds hL σ₀)
  simp only [Category.assoc, tensorHom_fst_assoc, Category.id_comp] at h
  refine Eq.trans ?_ h
  exact congrArg (freeSection hL σ₀ ≫ ·)
    ((congrArg (· ≫ _) (lift_fst _ _)).symm.trans (Category.assoc _ _ _))

/-- The entry in `C` of the section of free objects is the underlying functor at the entry of
the section in `A`. -/
theorem freeSection_snd_fibreSource :
    freeSection hL σ₀ ≫ fibreSnd p f g _ ≫ leftModuleOfFunctor.fibreSource hgp 0 =
      σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ snd _ _ ≫ hL.underlying ≫
          leftModuleOfFunctor.fibreSource hgp 0 := by
  have h := congrArg (· ≫ snd _ _ ≫ leftModuleOfFunctor.fibreSource hgp 0)
    (freeSection_barEnds hL σ₀)
  simp only [Category.assoc, tensorHom_snd_assoc] at h
  refine Eq.trans ?_ h
  exact congrArg (freeSection hL σ₀ ≫ ·)
    ((congrArg (· ≫ _) (lift_snd _ _)).symm.trans (Category.assoc _ _ _))

omit hgp

variable {a₀ : (fibre p (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
  {c : (deltaUnderlying 1 qC : SSet.{u}) _⦋0⦌}
  {T₂ : (deltaUnderlying 1 qC : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶
    (deltaUnderlying 1 qC : SSet.{u})}

omit σ₀ in
/-- The image of a unit tensored with `c` is `c`, as maps out of any simplicial set. -/
theorem areNaturallyEquivalent_unit_image (hqC : IsDeltaMonoidal 1 qC)
    (hg : IsMonoidalFunctor p qC g) (ha₀ : IsMonoidalUnit p a₀)
    (hT₂ : IsMonoidalProduct qC T₂) :
    AreNaturallyEquivalent
      (lift (SSet.const (X := U) ((fibreMap g hg.1 (NDelta.corolla 1)).app _ a₀))
        (SSet.const c) ≫ T₂) (SSet.const c) := by
  obtain ⟨hp, W, y, e, hW, he⟩ := ha₀
  have := hp.isCoCartesianFibration.1
  have := hqC.isCoCartesianFibration.1
  have := quasicategory_fibre p (NDelta.corolla.{u} 1)
  have := quasicategory_fibre qC (NDelta.corolla.{u} 1)
  obtain ⟨G, hG⟩ := hqC.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1)))
  obtain ⟨h, ⟨hh, hhc⟩, h₀, h₁⟩ := id hW
  have hWG : AreEquivalentMaps (W ≫ fibreMap g hg.1 (NDelta.corolla 1))
      (fibreMap g hg.1 (NDelta.pt fun _ => ⦋0⦌) ≫ G) := by
    refine hG.areEquivalentMaps_of_transformation hqC.isCoCartesianFibration
      (G := h ≫ g) ⟨?_, fun k => ?_⟩ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (h ≫ ·) hg.1).trans hh)
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hg.2 _ (hhc k)
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) h₀).trans (Subcomplex.lift_ι _ _).symm)
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) h₁).trans
        ((Category.assoc _ _ _).trans ((congrArg (W ≫ ·) (Subcomplex.lift_ι _ _).symm).trans
          (Category.assoc _ _ _).symm)))
  let z := (fibreMap g hg.1 (NDelta.pt fun _ => ⦋0⦌)).app _ y
  -- the image of the unit is a value of `G`
  have h₂ : AreNaturallyEquivalent
      (SSet.const (X := (Δ[0] : SSet.{u})) ((fibreMap g hg.1 (NDelta.corolla 1)).app _ a₀))
      (SSet.const (G.app _ z)) := by
    have e₁ := (areNaturallyEquivalent_const_of_edge (P := (Δ[0] : SSet.{u})) e he).symm.comp_right
      (fibreMap g hg.1 (NDelta.corolla 1))
    have e₂ := (InfinityCat.AreEquivalentMaps.areNaturallyEquivalent hWG).comp_left
      (SSet.const (X := (Δ[0] : SSet.{u})) y)
    simp only [const_comp] at e₁ e₂
    exact (congrArg (AreNaturallyEquivalent · _) (const_comp a₀ _)).mp (e₁.trans e₂)
  have h₃ := ((Operators.areNaturallyEquivalent_lift h₂
    (areNaturallyEquivalent_refl (SSet.const c))).comp_right T₂).trans
      (InfinityCat.AreEquivalentMaps.areNaturallyEquivalent
        (hT₂.areEquivalentMaps_unit_const (c := c) hG z))
  have h₄ := h₃.comp_left (stdSimplex.isTerminalObj₀.from U)
  rw [← Category.assoc, comp_lift, comp_const, comp_const] at h₄
  exact h₄

variable (hg : IsMonoidalFunctor p qC g)
  (hsnd : AreNaturallyEquivalent (σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
    (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ snd _ _ ≫
      leftModuleOfFunctor.fibreSource (Category.id_comp p) 0) (SSet.const a₀))

include hg hsnd in
/-- **The entry in `C` of the section of free objects is the generator.** -/
theorem areNaturallyEquivalent_freeSection_snd (hqC : IsDeltaMonoidal 1 qC)
    (ha₀ : IsMonoidalUnit p a₀) (hT₂ : IsMonoidalProduct qC T₂)
    (hLc : AreNaturallyEquivalent (hL.underlying ≫ leftModuleOfFunctor.fibreSource hg.1 0)
      (lift (leftModuleOfFunctor.fibreSource (IsMonoidalFunctor.id p).1 0 ≫
        fibreMap g hg.1 (NDelta.corolla 1)) (SSet.const c) ≫ T₂)) :
    AreNaturallyEquivalent
      (freeSection hL σ₀ ≫ fibreSnd p f g _ ≫ leftModuleOfFunctor.fibreSource hg.1 0)
      (SSet.const c) := by
  have := hqC.isCoCartesianFibration.1
  have := quasicategory_fibre qC (NDelta.corolla.{u} 1)
  let Y := σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
    (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ snd _ _
  let g₁ := fibreMap g hg.1 (NDelta.corolla 1)
  have e₁ : freeSection hL σ₀ ≫ fibreSnd p f g _ ≫ leftModuleOfFunctor.fibreSource hg.1 0 =
      Y ≫ hL.underlying ≫ leftModuleOfFunctor.fibreSource hg.1 0 :=
    (freeSection_snd_fibreSource hL hg.1).trans ((congrArg (σ₀ ≫ ·)
      (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
  have e₂ : σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ snd _ _ ≫
        leftModuleOfFunctor.fibreSource (Category.id_comp p) 0 =
      Y ≫ leftModuleOfFunctor.fibreSource (Category.id_comp p) 0 :=
    (congrArg (σ₀ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  have h₀ : AreNaturallyEquivalent
      ((Y ≫ leftModuleOfFunctor.fibreSource (Category.id_comp p) 0) ≫ g₁)
      (SSet.const (g₁.app _ a₀)) := const_comp a₀ g₁ ▸ (e₂ ▸ hsnd).comp_right g₁
  have h₁ := (congrArg (AreNaturallyEquivalent _) ((comp_lift_const Y _ c T₂).trans
    (congrArg (fun b => lift b (SSet.const c) ≫ T₂) (Category.assoc _ _ _).symm))).mp
      (hLc.comp_left Y)
  rw [e₁]
  exact h₁.trans (((Operators.areNaturallyEquivalent_lift h₀
    (areNaturallyEquivalent_refl (SSet.const c))).comp_right T₂).trans
      (areNaturallyEquivalent_unit_image hqC hg ha₀ hT₂))

variable {hf : IsMonoidalFunctor p qB f}

omit hsnd hg in
/-- **The pair of ends of the section of free objects** is the identity and a constant. -/
theorem exists_areNaturallyEquivalent_freeSection_barEnds (hp : IsDeltaMonoidal 1 p)
    (hB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC) (hg : IsMonoidalFunctor p qC g)
    {σ₁ : (deltaUnderlying 1 qB : SSet.{u}) ⟶ fibre (barToBase p
      (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra p (𝟙 A)))
        (NDelta.pt fun _ => ⦋0⦌)}
    (hfst : AreNaturallyEquivalent (σ₁ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ fst _ _ ≫
        rightModuleOfFunctor.markedSource hf.1) (𝟙 _))
    (hc : AreNaturallyEquivalent
      (freeSection hL σ₁ ≫ fibreSnd p f g _ ≫ leftModuleOfFunctor.fibreSource hg.1 0)
      (SSet.const c)) :
    ∃ n, (∃ e : Edge ((leftModuleOfFunctor.fibreSource hg.1 0).app _ n) c, IsInvertibleEdge e) ∧
      AreNaturallyEquivalent (rightModuleOfFunctor.markedSource hf.1 ≫ freeSection hL σ₁ ≫
          barEnds p (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g))
        (lift (𝟙 _) (SSet.const n)) := by
  obtain ⟨hR, hU, v, huv, hvu⟩ := rightModuleOfFunctor.isEquivalence_fibreSource hp hB hf
  obtain ⟨hN, hV, l, hul, hlu⟩ := leftModuleOfFunctor.isEquivalence_fibreSource hp hqC hg
  let X := freeSection hL σ₁ ≫ fibreFst p f g _
  let Y := freeSection hL σ₁ ≫ fibreSnd p f g _
  have hX : AreNaturallyEquivalent X v := by
    have h₁ := huv.comp_left X
    have h₂ := (areNaturallyEquivalent_freeSection_fst hL hfst).comp_right v
    simp only [X, Category.assoc, Category.comp_id, Category.id_comp] at h₁ h₂ ⊢
    exact h₁.trans h₂
  have hY : AreNaturallyEquivalent Y (SSet.const (l.app _ c)) := by
    have h₁ := hul.comp_left Y
    have h₂ := hc.comp_right l
    simp only [Y, Category.assoc, Category.comp_id] at h₁ h₂ ⊢
    exact (congrArg (AreNaturallyEquivalent _) (const_comp c l)).mp (h₁.trans h₂)
  obtain ⟨e, he⟩ := hlu.exists_edge c
  refine ⟨l.app _ c, ⟨e, he⟩, ?_⟩
  have h := Operators.areNaturallyEquivalent_lift
    ((hX.comp_left (rightModuleOfFunctor.markedSource hf.1)).trans huv.symm)
    (hY.comp_left (rightModuleOfFunctor.markedSource hf.1))
  rw [← comp_lift, comp_const] at h
  rwa [show lift X Y = freeSection hL σ₁ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
    (leftModuleOfFunctor.toAlgebra qC g) from (comp_lift _ _ _).symm] at h

end

section Colours

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {B C : SymmetricMonoidalInfinityCategory.{u}}
  {f : A ⟶ associativeMonoidalTotal B.proj} {g : A ⟶ associativeMonoidalTotal C.proj}
  {S : (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) ⟶
    fibre (IsExteriorProduct.barProj f g p) (NDelta.pt fun _ => ⦋0⦌)}

/-- The homotopy category of the monoidal infinity-category, as objects over `{*, 1}`. -/
theorem isEquivalence_assocColours (C : SymmetricMonoidalInfinityCategory.{u}) :
    (Operators.assocColours C).IsEquivalence := by
  have := isIso_associativeUnderlying C.proj
  have : Quasicategory (underlying C.proj : SSet.{u}) := C.underlyingQCat.property
  have := C.isSymmetricMonoidal
  have := (isDeltaMonoidal_associativeMonoidal C.proj).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : (mapHomotopyCategory ((truncation 2).map
      (associativeUnderlying C.proj))).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_of_isIso (associativeUnderlying C.proj))
  exact Functor.isEquivalence_trans _ (Operators.underlyingToColours C)

/-- **In the homotopy category the entry in `B` of a section is an equivalence.** -/
theorem isEquivalence_freeSection_fstColours (hB : IsDeltaMonoidal 1 (associativeMonoidal B.proj))
    (hfp : f ≫ associativeMonoidal B.proj = p)
    (hS : AreNaturallyEquivalent
      (S ≫ fibreFst p f g _ ≫ rightModuleOfFunctor.markedSource hfp) (𝟙 _)) :
    (mapHomotopyCategory ((truncation 2).map S) ⋙
      IsExteriorProduct.fstColours hfp).IsEquivalence := by
  have := hB.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := isEquivalence_assocColours B
  obtain ⟨η⟩ := hS.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp, hoFunctor.map_id] at η
  exact Functor.isEquivalence_of_iso
    (((Functor.leftUnitor _).symm.trans (Functor.isoWhiskerRight η.symm
      (Operators.assocColours B))))

/-- **In the homotopy category the entry in `C` of a section with constant entry is constant.** -/
theorem nonempty_iso_freeSection_sndColours (hB : IsDeltaMonoidal 1 (associativeMonoidal B.proj))
    (hC : IsDeltaMonoidal 1 (associativeMonoidal C.proj))
    (hgp : g ≫ associativeMonoidal C.proj = p)
    {c : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌}
    (hS : AreNaturallyEquivalent
      (S ≫ fibreSnd p f g _ ≫ leftModuleOfFunctor.fibreSource hgp 0) (SSet.const c)) :
    Nonempty (mapHomotopyCategory ((truncation 2).map S) ⋙ IsExteriorProduct.sndColours hgp ≅
      (Functor.const _).obj ((Operators.assocColours C).obj (HomotopyCategory.mk c))) := by
  have := hB.isCoCartesianFibration.1
  have := hC.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (fibre (associativeMonoidal C.proj) (NDelta.pt fun _ => ⦋0 + 1⦌) :
      SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨η⟩ := hS.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at η
  obtain ⟨κ⟩ := nonempty_iso_mapHomotopyCategory_const
    (X := (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u})) c
  exact ⟨Functor.isoWhiskerRight η (Operators.assocColours C) ≪≫
    Functor.isoWhiskerRight κ (Operators.assocColours C) ≪≫ Functor.constComp _ _ _⟩

end Colours

end InfinityCat.functorBar
