import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.LocalInitial
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.InfinityCat.RestrictsPullback

/-!
# Loci in the base change to an affine

The base change of `f : X ⟶ Y` to the affine of a point descends along basic covers with `X` and
`Y`.  The functions of the point give functions on it, and over a localisation of the point the
base change to the localised point is the locus of the element inverted.

## Main results

* `DerivedGeometry.pointFibreProduct.exists_edge_over`: edges of the base change.
* `DerivedGeometry.pointFibreProduct.hasBasicDescent`: descent.
* `DerivedGeometry.pointFibreProduct.exists_isStronglyInitial_locus`: loci.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

/-- Edges of one class keep one class when their ends are renamed. -/
theorem homMk_ofEq_congr {Y : SSet.{u}} {a b a' b' : Y _⦋0⦌} {e e' : Edge a b}
    (h : homMk e.toTruncated = homMk e'.toTruncated) (ha : a = a') (hb : b = b') :
    homMk (e.ofEq ha hb).toTruncated = homMk (e'.ofEq ha hb).toTruncated := by
  subst ha hb
  exact h

namespace pointFibreProduct

variable {X Y : SSet.{u + 1}} {f : X ⟶ Y} {y : Y _⦋0⦌}

/-- The arrow carried by a point of the base change, into the image of that point. -/
abbrev pointArrow (c : (pointFibreProduct f y : SSet.{u + 1}) _⦋0⦌) :
    Edge y (f.app _ c.1.1) :=
  (slicePointEdge c.1.2).ofEq rfl c.2.symm

/-- **Edges of the base change** lie over the edges compatible with the arrows of their ends. -/
theorem exists_edge_over [Quasicategory Y]
    {c c' : (pointFibreProduct f y : SSet.{u + 1}) _⦋0⦌} (g : Edge c.1.1 c'.1.1)
    (h : homMk (pointArrow c).toTruncated ≫ homMk (g.map f).toTruncated =
      homMk (pointArrow c').toTruncated) :
    ∃ G : Edge c c', G.edge.1.1 = g.edge := by
  let sl := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  have hsl : leftFibrations sl := altSlice.leftFibrations_forget _
  have hid : sl.app _ (sliceIdentity y) = y := SSet.yonedaEquiv_const y
  have hi : IsStronglyInitial (sliceIdentity y) := HomInitial.isStronglyInitial_identity y
  obtain ⟨ω⟩ := hi.nonempty_edge c.1.2
  obtain ⟨a⟩ := hi.nonempty_edge c'.1.2
  have hω := homMk_slicePointEdge ω ((ω.map sl).ofEq hid rfl) rfl
  have ha := homMk_slicePointEdge a ((a.map sl).ofEq hid rfl) rfl
  let ω' : Edge y (f.app _ c.1.1) := (ω.map sl).ofEq hid c.2.symm
  let a' : Edge y (f.app _ c'.1.1) := (a.map sl).ofEq hid c'.2.symm
  have hω' : homMk (pointArrow c).toTruncated = homMk ω'.toTruncated :=
    homMk_ofEq_congr hω rfl c.2.symm
  have ha' : homMk (pointArrow c').toTruncated = homMk a'.toTruncated :=
    homMk_ofEq_congr ha rfl c'.2.symm
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff ω' (g.map f) a').2 (by rw [← hω', ← ha']; exact h)
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hsl.exists_triangle ω.edge a.edge τ.simplex
    (ω.src_eq.trans a.src_eq.symm) τ.d₂ τ.d₁
  let E : Edge c.1.2 c'.1.2 := Edge.mk ((altSlice _).δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      ((congrArg ((altSlice _).δ 0) hσ₂).trans ω.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
      ((congrArg ((altSlice _).δ 0) hσ₁).trans a.tgt_eq))
  have hE : f.app (op ⦋1⦌) g.edge = sl.app _ E.edge :=
    τ.d₀.symm.trans ((congrArg (Y.δ 0) hσ.symm).trans (δ_naturality_apply sl 0 σ).symm)
  exact ⟨Edge.mk ⟨(g.edge, E.edge), hE⟩
    (Subtype.ext (Prod.ext g.src_eq E.src_eq)) (Subtype.ext (Prod.ext g.tgt_eq E.tgt_eq)), rfl⟩

variable {k : Type u} [CommRing k] {B : SSet.{u + 1}} [Quasicategory B]
  {π : B ⟶ nerve (CommAlgCat.{u} k)} (f) (q : Y ⟶ B) (y)

/-- The projection of the base change to the base. -/
abbrev toBase : (pointFibreProduct f y : SSet.{u + 1}) ⟶ B :=
  ((pointFibreProduct f y).ι ≫ snd _ _) ≫ altSlice.forget (SSet.const y : Δ[0] ⟶ Y) ≫ q

/-- The function on the base change of an element of the ring of the point. -/
abbrev pointValue (a : pointRing π q y) (c : (pointFibreProduct f y : SSet.{u + 1}) _⦋0⦌) :
    pointRing π (toBase f y q) c :=
  (pointMap π q (slicePointEdge c.1.2)).hom a

variable {f q y}

omit [Quasicategory B] in
/-- The values of an element are natural on the slice. -/
theorem isNaturalElement_sliceValue [Quasicategory Y] (a : pointRing π q y) :
    IsNaturalElement π (altSlice.forget (SSet.const y : Δ[0] ⟶ Y) ≫ q)
      fun w ↦ (pointMap π q (slicePointEdge w)).hom a := fun {w w'} e ↦ by
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge e
  have h : pointMap π q (slicePointEdge w) ≫ pointMap π q (forgetEdge e) =
      pointMap π q (slicePointEdge w') := nerve.homEquiv_comp (t.map (q ≫ π))
  exact congrArg (fun m ↦ m.hom a) h

omit [Quasicategory B] in
/-- The values of an element are natural on the base change. -/
theorem isNaturalElement_pointValue [Quasicategory Y] (a : pointRing π q y) :
    IsNaturalElement π (toBase f y q) (pointValue f y q a) := fun e ↦
  isNaturalElement_sliceValue a (e.map ((pointFibreProduct f y).ι ≫ snd _ _))

omit [Quasicategory B] in
/-- The base change is left fibred over the base. -/
theorem leftFibrations_toBase [Quasicategory Y]
    (hf : leftFibrations (f ≫ q)) : leftFibrations (toBase f y q) := by
  have h : toBase f y q = ((pointFibreProduct f y).ι ≫ fst _ _) ≫ f ≫ q := by
    rw [toBase, Category.assoc, Category.assoc]
    exact congrArg (· ≫ q) (isPullback_fibreProduct f
      (altSlice.forget (SSet.const y : Δ[0] ⟶ Y))).w.symm |>.trans (by simp only [Category.assoc]; rfl)
  rw [h]
  exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
      (isPullback_fibreProduct f _).flip (altSlice.leftFibrations_forget _)) hf

/-- **The base change descends along basic covers.** -/
theorem hasBasicDescent (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s))
    (hq : leftFibrations q) (hqd : HasBasicDescent π q) (hf : HasBasicDescent π (f ≫ q)) :
    HasBasicDescent π (toBase f y q) := by
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  intro s n g hg
  let σ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσq : leftFibrations (σ ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hq
  have hid := HomInitial.isStronglyInitial_identity (X := Y) y
  have hW := hasBasicDescent_of_isStronglyInitial hrep hσq hid s n g hg
  let i := (isPullback_fibreProduct f σ).flip.isoPullback
  refine Restricts.of_trivialFibration (W := Over.mk (pullback.snd σ f ≫ f ≫ q))
    (Over.homMk i.hom ?_) ?_ ?_
    (Restricts.pullback (W := Over.mk (σ ≫ q)) (S := Over.mk q) (Over.homMk σ) hσ hσq hq f hW
      (hqd s n g hg) (hf s n g hg))
  · show i.hom ≫ pullback.snd σ f ≫ f ≫ q = toBase f y q
    rw [← pullback.condition_assoc, IsPullback.isoPullback_hom_fst_assoc]
    rfl
  · exact MorphismProperty.rlp_of_isIso _ i.hom
  · exact MorphismProperty.rlp_of_isIso _ i.hom

end pointFibreProduct

/-- Being a localisation at the value of an element depends on the simplex of the edge. -/
theorem IsLocalisationAt.of_edge_eq_of_id {k : Type u} [CommRing k] {B Y : SSet.{u + 1}}
    {π : B ⟶ nerve (CommAlgCat.{u} k)} {q : Y ⟶ B} {x x' z z' : Y _⦋0⦌} {e : Edge x z}
    {e' : Edge x' z'} (h : e.edge = e'.edge) (i : Edge x x') (hi : i.edge = (Edge.id x).edge)
    {a : pointRing π q x} (he : IsLocalisationAt π (e.map q) a) :
    IsLocalisationAt π (e'.map q) ((pointMap π q i).hom a) := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : z = z' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  obtain rfl : i = Edge.id x := Edge.ext hi
  rw [show pointMap π q (Edge.id x) = 𝟙 _ from
    (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _)]
  exact he

namespace pointFibreProduct

variable {k : Type u} [CommRing k] {B X Y : SSet.{u + 1}} [Quasicategory B]
  {π : B ⟶ nerve (CommAlgCat.{u} k)} {f : X ⟶ Y} {q : Y ⟶ B}

/-- **The locus of an element inverted by a localisation.**  An initial point of the base change
to the localised point gives one of the locus in the base change to the point. -/
theorem exists_isStronglyInitial_locus [Quasicategory X] (hq : leftFibrations q) {y y' : Y _⦋0⦌}
    (l : Edge y y') {a : pointRing π q y} (hl : IsLocalisationAt π (l.map q) a)
    {c' : (pointFibreProduct f y' : SSet.{u + 1}) _⦋0⦌} (hc' : IsStronglyInitial c') :
    ∃ (c : (pointFibreProduct f y : SSet.{u + 1}) _⦋0⦌)
      (hmem : c ∈ unitLocus π (toBase f y q) (pointValue f y q a)) (hx : c.1.1 = c'.1.1),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex (pointFibreProduct f y : SSet.{u + 1})
        (unitLocus π (toBase f y q) (pointValue f y q a)) : SSet.{u + 1}))
          ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hmem⟩ ∧
      homMk l.toTruncated ≫ homMk (pointArrow c').toTruncated =
        homMk ((pointArrow c).ofEq rfl (congrArg (f.app _) hx)).toTruncated := by
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  let σ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  let σ' := altSlice.forget (SSet.const y' : Δ[0] ⟶ Y)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσ' : leftFibrations σ' := altSlice.leftFibrations_forget _
  have hσq : leftFibrations (σ ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hq
  have ho : IsStronglyInitial (sliceIdentity y) := HomInitial.isStronglyInitial_identity y
  have ho' : IsStronglyInitial (sliceIdentity y') := HomInitial.isStronglyInitial_identity y'
  have hoy : σ.app _ (sliceIdentity y) = y := SSet.yonedaEquiv_const y
  -- the localised identity is initial in the locus of the slice
  obtain ⟨w, E, hw, hE⟩ := hσ.exists_edge_lift (sliceIdentity y) (l.ofEq hoy.symm rfl)
  let F : ∀ w, pointRing π (σ ≫ q) w := fun w ↦ (pointMap π q (slicePointEdge w)).hom a
  have hF : IsNaturalElement π (σ ≫ q) F := isNaturalElement_sliceValue a
  have hEl : IsLocalisationAt π ((E.map σ).map q) (F (sliceIdentity y)) :=
    IsLocalisationAt.of_edge_eq_of_id (e := l) (e' := E.map σ) hE.symm
      (slicePointEdge (sliceIdentity y))
      ((congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans
        (congrArg (fun φ ↦ Y.map φ y) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))) hl
  have hwmem : w ∈ unitLocus π (σ ≫ q) F := by
    show IsUnit (F w)
    rw [← hF E]
    exact hEl.isUnit
  have : Quasicategory (altSlice (SSet.const y : Δ[0] ⟶ Y)) := quasicategory_of_leftFibrations hσ
  have hwinit := IsLocalisationAt.isStronglyInitial_push (P := Set.univ) (hx := trivial) hσq hF
    (isStronglyInitial_univ ho) E hEl ⟨trivial, hwmem⟩
  let L := InfinityCat.fullSubcomplex (altSlice (SSet.const y : Δ[0] ⟶ Y)) (unitLocus π (σ ≫ q) F)
  let wL : (L : SSet.{u + 1}) _⦋0⦌ := ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hwmem⟩
  have hwL : IsStronglyInitial wL := by
    revert hwinit
    generalize_proofs hm
    revert hm
    rw [Set.univ_inter]
    exact fun _ h ↦ h
  let τ : (L : SSet.{u + 1}) ⟶ Y := L.ι ≫ σ
  have hτ : leftFibrations τ := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
    (InfinityCat.leftFibrations_fullSubcomplex_ι _ fun _ _ e ↦ hF.mem_unitLocus_of_edge e) hσ
  have hwy : τ.app _ wL = y' := hw
  obtain ⟨g, hg, hgo⟩ := leftFibrations.exists_map_of_isStronglyInitial hτ σ' ho' wL
    (hwy.trans (SSet.yonedaEquiv_const y').symm)
  -- the base change along it
  let i' := (isPullback_fibreProduct f σ').flip.isoPullback
  have hv := isStronglyInitial_pullbackMap hσ' hτ hg ho' (hgo.symm ▸ hwL)
    ((isStronglyInitial_app_iff_of_isIso i'.hom c').2 hc')
  let m : pullback σ' f ⟶ pullback τ f := pullback.lift (pullback.fst σ' f ≫ g) (pullback.snd σ' f)
    (by rw [Category.assoc, hg, pullback.condition])
  let ψ := (pointFibreProduct f y).ι ≫ snd _ _
  obtain ⟨ψ', hψ', sq⟩ := exists_isPullback_fullSubcomplex_preimage ψ (unitLocus π (σ ≫ q) F)
  have sq' := (sq.flip.paste_vert (isPullback_fibreProduct f σ).flip).flip
  let j := (sq'.flip).isoPullback
  let d := j.inv.app _ (m.app _ (i'.hom.app _ c'))
  have hd : IsStronglyInitial d := (isStronglyInitial_app_iff_of_isIso j.inv _).2 hv
  have h₁ : d.1.1.1 = c'.1.1 := by
    have e : i'.hom ≫ m ≫ j.inv ≫ (InfinityCat.fullSubcomplex _ _).ι ≫
        (pointFibreProduct f y).ι ≫ fst _ _ = (pointFibreProduct f y').ι ≫ fst _ _ := by
      refine (congrArg (fun φ ↦ i'.hom ≫ m ≫ φ)
        (sq'.flip.isoPullback_inv_snd : j.inv ≫ _ = _)).trans ?_
      exact (congrArg (i'.hom ≫ ·) (pullback.lift_snd _ _ _)).trans
        (IsPullback.isoPullback_hom_snd _)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) c'
  have h₂ : d.1.1.2 = (g.app _ c'.1.2).1 := by
    have e : i'.hom ≫ m ≫ j.inv ≫ (InfinityCat.fullSubcomplex _ _).ι ≫
        (pointFibreProduct f y).ι ≫ snd _ _ =
          ((pointFibreProduct f y').ι ≫ snd _ _) ≫ g ≫ L.ι := by
      rw [← hψ']
      refine (congrArg (fun φ ↦ i'.hom ≫ m ≫ φ) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ L.ι) (sq'.flip.isoPullback_inv_fst : j.inv ≫ _ = _)))).trans ?_
      exact (congrArg (i'.hom ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans
        (Category.assoc _ _ _))).trans (IsPullback.isoPullback_hom_fst_assoc _ _)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) c'
  refine ⟨d.1, (vertex_mem_fullSubcomplex_iff _).1 d.2, h₁, hd, ?_⟩
  -- its arrow
  obtain ⟨ω⟩ := ho'.nonempty_edge c'.1.2
  have hω := homMk_slicePointEdge ω ((ω.map σ').ofEq (SSet.yonedaEquiv_const y') rfl) rfl
  let η : Edge w (g.app _ c'.1.2).1 := ((ω.map g).map L.ι).ofEq (congrArg Subtype.val hgo) rfl
  have hE' := homMk_slicePointEdge E ((E.map σ).ofEq hoy rfl) rfl
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge η
  have hend : σ.app _ (g.app _ c'.1.2).1 = f.app _ c'.1.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) c'.1.2).trans c'.2.symm
  have hη : ((forgetEdge η).ofEq hw hend).edge =
      (((ω.map σ').ofEq (SSet.yonedaEquiv_const y') rfl).ofEq rfl c'.2.symm).edge :=
    congrArg (fun φ ↦ φ.app (op ⦋1⦌) ω.edge) hg
  have hl' : ((E.map σ).ofEq hoy hw).edge = l.edge := hE
  have key := (TwoCells.nonempty_compStruct_iff ((slicePointEdge w).ofEq rfl hw)
    ((forgetEdge η).ofEq hw hend) ((slicePointEdge (g.app _ c'.1.2).1).ofEq rfl hend)).1
    ⟨t.ofEq rfl rfl rfl⟩
  rw [homMk_ofEq_congr hE' rfl hw, show ((E.map σ).ofEq hoy rfl).ofEq rfl hw = l from Edge.ext hl',
    show (forgetEdge η).ofEq hw hend = _ from Edge.ext hη,
    ← homMk_ofEq_congr hω rfl c'.2.symm] at key
  refine key.trans (congrArg (fun e ↦ homMk e.toTruncated) (Edge.ext ?_))
  exact congrArg (fun w ↦ (slicePointEdge w).edge) h₂.symm

end pointFibreProduct

end DerivedGeometry

end
