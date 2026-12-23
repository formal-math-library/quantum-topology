import Canon.Lemmas.DerivedGeometry.ArtinStack.FunctionLoci
import Canon.Lemmas.DerivedGeometry.ArtinStack.LevelIndependence
import Canon.Lemmas.DerivedGeometry.ArtinStack.OpenDiagonal
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothSource
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.PointLocus
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitLocus

/-!
# Affine opens of any prestack are smooth

Let an affine open part of a prestack be given, and another affine over it.  Their fibre product is
an open part of the latter affine, so it is covered by localisations, and smoothness is local on the
source.  So the first affine is smooth over the prestack, whatever the diagonal of the prestack.

## Main results

* `DerivedGeometry.Prestack.exists_common_refinement`: fibre products of smooth affines.
* `DerivedGeometry.isSmooth_of_smooth_cover`: smoothness over an affine that is covered.
* `DerivedGeometry.Prestack.IsAffineOpenPoint.isSmoothOfLevel`: affine opens.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **The fibre product of two smooth affines** is smooth over both, and pairs of maps to a common
point factor through it. -/
theorem Prestack.exists_common_refinement {Y : Prestack k} {a b : Y.points _⦋0⦌}
    (ha : IsSmoothPoint Y a) (hb : IsSmoothPoint Y b) :
    ∃ (c : Y.points _⦋0⦌) (α : Edge a c) (β : Edge b c),
      animatedAlgebras.IsSmooth (Y.proj.app _ α.edge) ∧
        animatedAlgebras.IsSmooth (Y.proj.app _ β.edge) ∧
          ∀ {y : Y.points _⦋0⦌} (e : Edge a y) (_ : Edge b y),
            ∃ g : Edge c y, Nonempty (Edge.CompStruct α g e) := by
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations Y.proj := Y.property
  have := quasicategory_of_leftFibrations hq
  let τa := altSlice.forget (const a : Δ[0] ⟶ Y.points)
  let τb := altSlice.forget (const b : Δ[0] ⟶ Y.points)
  have hτa : leftFibrations τa := altSlice.leftFibrations_forget _
  have hτb : leftFibrations τb := altSlice.leftFibrations_forget _
  have := quasicategory_of_leftFibrations hτa
  have := quasicategory_of_leftFibrations hτb
  have hia := HomInitial.isStronglyInitial_identity a
  have hib := HomInitial.isStronglyInitial_identity b
  obtain ⟨v, εa, hv, hεa⟩ := IsAffineMorphismWith.exists_edge_pullback isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hq hb hτa hia
  obtain ⟨v₂, εb, hv₂, hεb⟩ := IsAffineMorphismWith.exists_edge_pullback isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hq ha hτb hib
  let w := (pullbackSymmetry τb τa).hom.app _ v₂
  have hw : IsStronglyInitial w := (isStronglyInitial_app_iff_of_isIso _ v₂).2 hv₂
  obtain ⟨j⟩ := hw.nonempty_edge v
  have hwb : (pullback.snd τa τb).app _ w = (pullback.fst τb τa).app _ v₂ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullbackSymmetry_hom_comp_snd τb τa) _) v₂
  obtain ⟨η⟩ := hib.nonempty_edge ((pullback.snd τa τb).app _ v)
  obtain ⟨s⟩ := hib.nonempty_compStruct εb ((j.map (pullback.snd τa τb)).ofEq hwb rfl) η
  have hη : animatedAlgebras.IsSmooth (Y.proj.app _ (τb.app _ η.edge)) := by
    let s' := (s.map τb).map Y.proj
    have h' := isSmooth_δ_one s'.simplex (by rw [s'.d₂]; exact hεb) (by
      rw [s'.d₀]
      exact animatedAlgebras.isSmooth_of_isInvertibleEdge _
        (((isInvertibleEdge_of_edge_eq (f := j.map (pullback.snd τa τb))
          (f' := (j.map (pullback.snd τa τb)).ofEq hwb rfl) rfl
            ((hw.isInvertibleEdge hv j).map (pullback.snd τa τb))).map τb).map Y.proj))
    rw [s'.d₁] at h'
    exact h'
  let c := τa.app _ ((pullback.fst τa τb).app _ v)
  have hc : τb.app _ ((pullback.snd τa τb).app _ v) = c :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := τa) (g := τb)) (op ⦋0⦌)) v).symm
  refine ⟨c, (εa.map τa).ofEq (SSet.yonedaEquiv_const a) rfl,
    (η.map τb).ofEq (SSet.yonedaEquiv_const b) hc, hεa, hη, fun {y} e e' => ?_⟩
  obtain ⟨x, l, hx, hl⟩ := hτa.exists_edge_lift (sliceIdentity a)
    (e.ofEq (SSet.yonedaEquiv_const a).symm rfl)
  obtain ⟨x', l', hx', -⟩ := hτb.exists_edge_lift (sliceIdentity b)
    (e'.ofEq (SSet.yonedaEquiv_const b).symm rfl)
  obtain ⟨u, hu, -⟩ := exists_pullback_vertex τa τb x x' (hx.trans hx'.symm)
  obtain ⟨ω⟩ := hv.nonempty_edge u
  obtain ⟨t⟩ := hia.nonempty_compStruct εa ((ω.map (pullback.fst τa τb)).ofEq rfl hu) l
  exact ⟨((ω.map (pullback.fst τa τb)).map τa).ofEq rfl (by rw [hu, hx]),
    ⟨(t.map τa).ofEq rfl rfl hl⟩⟩

/-- **Smoothness over an affine that is covered.** Let `s` be initial in `S` and let a smooth family
cover a prestack over `S` whose points are smooth over `s`.  Then every smooth affine over the
prestack is smooth over `s`. -/
theorem isSmooth_of_smooth_cover {T S : SSet.{u + 1}} {τ : T ⟶ S} {p : S ⟶ animatedAlgebras k}
    (hl : leftFibrations (τ ≫ p)) {s : S _⦋0⦌} (hs : IsStronglyInitial s) {ι : Type (u + 1)}
    {x : ι → T _⦋0⦌} (hx : ∀ i, Prestack.IsSmoothPoint ⟨Over.mk (τ ≫ p), hl⟩ (x i))
    (hj : IsJointlySurjective (animatedAlgebras.piZero k) (τ ≫ p) x)
    (hxs : ∀ i (e : Edge s (τ.app _ (x i))), animatedAlgebras.IsSmooth (p.app _ e.edge))
    {w : T _⦋0⦌} (hw : Prestack.IsSmoothPoint ⟨Over.mk (τ ≫ p), hl⟩ w) (e : Edge s (τ.app _ w)) :
    animatedAlgebras.IsSmooth (p.app _ e.edge) := by
  choose d α β hα hβ huniv using fun i => Prestack.exists_common_refinement hw (hx i)
  have hc : ∀ i, Nonempty (Edge s (τ.app _ (d i))) := fun i => hs.nonempty_edge _
  let c := fun i => (hc i).some
  refine animatedAlgebras.IsSmooth.of_smooth_cover (g := e.map p)
    (fun i => (hs.nonempty_compStruct e ((α i).map τ) (c i)).some.map p) hα (fun P => ?_)
    fun i => ?_
  · obtain ⟨i, y, a, b, ha⟩ := hj w P
    obtain ⟨g, ⟨t⟩⟩ := huniv i a b
    exact ⟨i, seenPrimes_subset_of_comp (animatedAlgebras.piZero k) (t.map (τ ≫ p)) ha⟩
  · obtain ⟨ε⟩ := hs.nonempty_edge (τ.app _ (x i))
    obtain ⟨t⟩ := hs.nonempty_compStruct ε ((β i).map τ) (c i)
    exact animatedAlgebras.IsSmooth.comp (t.map p) (hxs i ε) (hβ i)

/-- **The fibre product of an affine open with another affine** is the part of the latter that lies
over the open. -/
theorem exists_isEquivalence_openPart {Y : Over (animatedAlgebras k)} (hY : leftFibrations Y.hom)
    {P : Set (Y.left _⦋0⦌)} (hP : ∀ a b, Edge a b → a ∈ P → b ∈ P) {y : AffineOver Y}
    {hy : y ∈ (InfinityCat.fullSubcomplex Y.left P).obj (op ⦋0⦌)}
    (hi : IsStronglyInitial (X := (InfinityCat.fullSubcomplex Y.left P : SSet.{u + 1})) ⟨y, hy⟩)
    (z : AffineOver Y) :
    ∃ Φ : y.fibreProduct z ⟶ Over.mk ((InfinityCat.fullSubcomplex
        (altSlice (SSet.const z : Δ[0] ⟶ Y.left)) {x | z.toStack.app _ x ∈ P}).ι ≫
          z.toStack ≫ Y.hom),
      InfinityCat.IsEquivalence Φ.left ∧ ∀ w : AffineOver (y.fibreProduct z),
        (Φ.left.app _ w).1 = w.1.2 := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.left := quasicategory_of_leftFibrations hY
  let ι := (InfinityCat.fullSubcomplex Y.left P).ι
  have hyl : leftFibrations y.toStack := altSlice.leftFibrations_forget _
  have hzl : leftFibrations z.toStack := altSlice.leftFibrations_forget _
  have hι := leftFibrations_fullSubcomplex_ι P hP
  -- the affine of the open is the open
  let f : altSlice (SSet.const y : Δ[0] ⟶ Y.left) ⟶
      (InfinityCat.fullSubcomplex Y.left P : SSet.{u + 1}) :=
    SSet.Subcomplex.lift y.toStack (range_le_fullSubcomplex _ fun x =>
      hP _ _ (slicePointEdge x) ((vertex_mem_fullSubcomplex_iff _).1 hy))
  have hf : f ≫ ι = y.toStack := SSet.Subcomplex.lift_ι _ _
  have hfe : InfinityCat.IsEquivalence f := leftFibrations.isEquivalence_of_isStronglyInitial
    hyl hι f hf (HomInitial.isStronglyInitial_identity y) (by
      have : f.app _ (sliceIdentity y) = ⟨y, hy⟩ := Subtype.ext (SSet.yonedaEquiv_const y)
      rwa [this])
  obtain ⟨f', -, sq'⟩ := exists_isPullback_fullSubcomplex_preimage z.toStack P
  let sq := isPullback_fibreProduct y.toStack z.toStack
  let Φ := sq'.flip.lift (((pointFibreProduct y.toStack z).ι ≫ fst _ _) ≫ f)
    ((pointFibreProduct y.toStack z).ι ≫ snd _ _) (by
      rw [Category.assoc]
      exact (congrArg (_ ≫ ·) hf).trans sq.w)
  have h₁ : Φ ≫ f' = _ := sq'.flip.lift_fst _ _ _
  have h₂ : Φ ≫ _ = _ := sq'.flip.lift_snd _ _ _
  refine ⟨Over.homMk Φ ?_, isEquivalence_of_isPullback sq sq'.flip hzl hzl
    (isEquivalence_of_isIso (𝟙 _)) hfe (hf.trans (Category.comp_id _).symm)
    (isEquivalence_of_isIso (𝟙 _)) ((Category.id_comp _).trans (Category.comp_id _).symm) h₁
    (h₂.trans (Category.comp_id _).symm), fun w => ?_⟩
  · have h := congrArg (· ≫ Y.hom) sq.w
    simp only [Category.assoc] at h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z.toStack ≫ Y.hom) h₂).trans
      ((Category.assoc _ _ _).trans h.symm))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) w

/-- The restriction of a function to a part of a prestack. -/
theorem IsNaturalElement.fullSubcomplex_ι {B X : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
    {p : X ⟶ B} {r : ∀ x : X _⦋0⦌, pointRing π p x} (hr : IsNaturalElement π p r)
    (U : Set (X _⦋0⦌)) : IsNaturalElement π ((InfinityCat.fullSubcomplex X U).ι ≫ p)
      fun x => r x.1 := fun e => hr (e.map (InfinityCat.fullSubcomplex X U).ι)

/-- The locus where a function on an affine is invertible is affine. -/
theorem IsNaturalElement.isAffineSubprestack {B X : SSet.{u + 1}}
    {π : B ⟶ nerve (CommAlgCat.{u} k)} (hπ : HasLocalisations π) {p : X ⟶ B}
    (hp : leftFibrations p) {r : ∀ x : X _⦋0⦌, pointRing π p x} (hr : IsNaturalElement π p r)
    {x : X _⦋0⦌} (hx : IsStronglyInitial x) : IsAffineSubprestack (unitLocus π p r) := by
  obtain ⟨y, -, hy, -, h⟩ := exists_isStronglyInitial_inter_unitLocus hπ hp hr (P := Set.univ)
    (fun _ _ => trivial) (hx := Set.mem_univ _) (isStronglyInitial_univ hx)
  have key : ∀ P : Set (X _⦋0⦌), P = Set.univ ∩ unitLocus π p r → IsAffineSubprestack P := by
    rintro _ rfl
    exact ⟨_, h⟩
  exact key _ (Set.univ_inter _).symm

namespace Prestack

variable [Algebra ℚ k]

/-- **Smooth affines over an open part of an affine** are smooth over the affine, if the part is
covered by loci of functions. -/
theorem isSmooth_of_isSmoothPoint_unitLocus {S : Prestack k} {s : S.points _⦋0⦌}
    (hs : IsStronglyInitial s) {U : Set (S.points _⦋0⦌)} (hup : ∀ a b, Edge a b → a ∈ U → b ∈ U)
    {T : Type u} {r : T → ∀ x, pointRing (animatedAlgebras.piZero k) S.proj x}
    (hr : ∀ t, IsNaturalElement (animatedAlgebras.piZero k) S.proj (r t))
    (hrU : ∀ t, unitLocus (animatedAlgebras.piZero k) S.proj (r t) ⊆ U)
    (hcov : ∀ x ∈ U, IsField (pointRing (animatedAlgebras.piZero k) S.proj x) →
      ∃ t, x ∈ unitLocus (animatedAlgebras.piZero k) S.proj (r t))
    {hl : leftFibrations ((InfinityCat.fullSubcomplex S.points U).ι ≫ S.proj)}
    {w : (InfinityCat.fullSubcomplex S.points U : SSet) _⦋0⦌}
    (hw : IsSmoothPoint ⟨Over.mk ((InfinityCat.fullSubcomplex S.points U).ι ≫ S.proj), hl⟩ w)
    (e : Edge s w.1) : animatedAlgebras.IsSmooth (S.proj.app _ e.edge) := by
  have := animatedAlgebras.quasicategory k
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  let Q : Prestack k := ⟨Over.mk ((InfinityCat.fullSubcomplex S.points U).ι ≫ S.proj), hl⟩
  have hdiag : HasAffineDiagonal Q.proj := HasAffineDiagonal.fullSubcomplex_ι_comp S.property hup
    (IsArtinOfLevel.hasAffineDiagonal S.property ⟨s, hs⟩)
  choose y hy using fun t => IsNaturalElement.isAffineSubprestack (hasLocalisations_piZero hT)
    S.property (@hr t) hs
  choose v hv hvi using fun t => isStronglyInitial_fullSubcomplex_of_subset (P := U)
    (hrU t) (R := unitLocus (animatedAlgebras.piZero k) Q.proj fun q => r t q.1)
    (fun _ => Iff.rfl) (hy t)
  have hQr := fun t => IsNaturalElement.isZariskiOpen
    (@IsNaturalElement.fullSubcomplex_ι _ _ _ _ _ _ _ (@hr t) U)
  refine isSmooth_of_smooth_cover hl hs (ι := ULift.{u + 1} T) (x := fun t => (v t.down).1)
    (fun t => isSmoothPoint_of_isAffineOpenPoint hT hdiag ⟨_, hQr t.down, (v t.down).2, hvi t.down⟩)
    (isJointlySurjective_of_opens (Y := Q) (fun t => hvi t.down) fun x hx => ?_)
    (fun t => ?_) hw e
  · obtain ⟨t, ht⟩ := hcov x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2) hx
    exact ⟨⟨t⟩, ht⟩
  · have key : ∀ {b : S.points _⦋0⦌} (_ : b = (y t.down).1) (e : Edge s b),
        animatedAlgebras.IsSmooth (S.proj.app _ e.edge) := by
      rintro _ rfl
      exact isSmooth_proj_of_isStronglyInitial (isZariskiOpen_univ _ _)
        (IsNaturalElement.isZariskiOpen (hr t.down)) hT (isStronglyInitial_univ hs) (hy t.down)
    exact key (hv t.down)

variable {Y : Prestack k}

/-- **The points over an affine that lie in an open part of a prestack** form an open part of the
affine, covered by localisations.  So they are smooth over the affine if they are smooth over
this part. -/
theorem isSmooth_of_isSmoothPoint_openPart {P : Set (Y.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P) (z : Y.points _⦋0⦌)
    {U : Set ((pointSlice Y z).points _⦋0⦌)}
    (hU : ∀ x, x ∈ U ↔ (altSlice.forget (const z : Δ[0] ⟶ Y.points)).app _ x ∈ P)
    {hl : leftFibrations ((InfinityCat.fullSubcomplex (pointSlice Y z).points U).ι ≫
      (pointSlice Y z).proj)}
    {w : (InfinityCat.fullSubcomplex (pointSlice Y z).points U : SSet) _⦋0⦌}
    (hw : IsSmoothPoint ⟨Over.mk ((InfinityCat.fullSubcomplex (pointSlice Y z).points U).ι ≫
      (pointSlice Y z).proj), hl⟩ w) (e : Edge (pointSlice.identityPoint Y z) w.1) :
    animatedAlgebras.IsSmooth ((pointSlice Y z).proj.app _ e.edge) := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨W, hW⟩ := hP z
  let T := {a : pointRing (animatedAlgebras.piZero k) Y.proj z // PrimeSpectrum.basicOpen a ≤ W}
  let r : T → ∀ x, pointRing (animatedAlgebras.piZero k) (pointSlice Y z).proj x := fun t x =>
    (pointMap (animatedAlgebras.piZero k) Y.proj (slicePointEdge x)).hom t.1
  refine isSmooth_of_isSmoothPoint_unitLocus (HomInitial.isStronglyInitial_identity z)
    (fun a b e ha => (hU b).2 (hP.mem_of_edge (e.map _) ((hU a).1 ha))) (r := r)
    (fun t => @pointFibreProduct.isNaturalElement_sliceValue _ _ _ _ _ _ _ _ t.1)
    (fun t x hx => (hU x).2
      ((hW _ (slicePointEdge x)).2 (((range_comap_subset_basicOpen_iff _ _).2 hx).trans t.2)))
    (fun x hx hf => ?_) hw e
  -- a point with values in a field
  let m := (pointMap (animatedAlgebras.piZero k) Y.proj (slicePointEdge x)).hom.toRingHom
  have hf' : IsField (pointRing (animatedAlgebras.piZero k) Y.proj
    ((altSlice.forget (const z : Δ[0] ⟶ Y.points)).app _ x)) := hf
  have := hf'.nontrivial
  have := hf'.isDomain
  have h0 : PrimeSpectrum.comap m ⊥ ∈ W := (hW _ (slicePointEdge x)).1 ((hU x).1 hx) ⟨⊥, rfl⟩
  obtain ⟨_, ⟨a, rfl⟩, ha, hle⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h0 W.isOpen
  obtain ⟨b, hb⟩ := hf'.mul_inv_cancel (a := m a) ha
  exact ⟨⟨a, hle⟩, IsUnit.of_mul_eq_one b hb⟩

/-- **Affine opens of a prestack are smooth over it**, whatever its diagonal. -/
theorem IsAffineOpenPoint.isSmoothOfLevel {y : Y.points _⦋0⦌}
    (hy : IsAffineOpenPoint Y y) (n : ℕ) : IsSmoothOfLevel (n + 1) Y.obj y := by
  intro z w hw
  have := pointSlice.quasicategory_base Y
  obtain ⟨P, hP, hyP, hinit⟩ := hy
  have hup : ∀ a b : Y.points _⦋0⦌, Edge a b → a ∈ P → b ∈ P := fun _ _ e => hP.mem_of_edge e
  obtain ⟨Φ, hΦ, hs⟩ := exists_isEquivalence_openPart (Y := Y.obj) Y.property hup hinit z
  have hS : leftFibrations (pointSlice Y z).proj := (pointSlice Y z).property
  let U : Set ((pointSlice Y z).points _⦋0⦌) := {x | (altSlice.forget (SSet.const z)).app _ x ∈ P}
  have hU : ∀ a b : (pointSlice Y z).points _⦋0⦌, Edge a b → a ∈ U → b ∈ U := fun _ _ e =>
    hP.mem_of_edge (e.map (altSlice.forget (SSet.const z)))
  have hl : leftFibrations ((InfinityCat.fullSubcomplex (pointSlice Y z).points U).ι ≫
      (pointSlice Y z).proj) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (leftFibrations_fullSubcomplex_ι U hU) hS
  have hd : HasAffineDiagonal ((InfinityCat.fullSubcomplex (pointSlice Y z).points U).ι ≫
      (pointSlice Y z).proj) := HasAffineDiagonal.fullSubcomplex_ι_comp hS hU
    (IsArtinOfLevel.hasAffineDiagonal hS ⟨_, HomInitial.isStronglyInitial_identity z⟩)
  have hw' : IsSmoothPoint ⟨Over.mk ((InfinityCat.fullSubcomplex (pointSlice Y z).points U).ι ≫
      (pointSlice Y z).proj), hl⟩ (Φ.left.app _ w) :=
    (isSmoothOfLevel_iff_isSmoothPoint (Y := ⟨Over.mk _, hl⟩) hd).1
      ((isSmoothOfLevel_iff_of_isEquivalence n (leftFibrations_fibreProduct Y.property y z) hl Φ hΦ
        (Edge.id _) (isInvertibleEdge_id _)).1 hw)
  have key : ∀ (x : (pointSlice Y z).points _⦋0⦌) (e : Edge (pointSlice.identityPoint Y z) x),
      x = w.1.2 → animatedAlgebras.IsSmooth ((pointSlice Y z).proj.app _ e.edge) →
        animatedAlgebras.IsSmooth (Y.proj.app _ (slicePointEdge w.1.2).edge) := by
    rintro _ e rfl he
    exact (slicePointEdge_mem_iff Y.proj (S := {e | animatedAlgebras.IsSmooth e}) isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge e).2 he
  obtain ⟨e⟩ := (HomInitial.isStronglyInitial_identity z).nonempty_edge (Φ.left.app _ w).1
  exact key _ e (hs w) (isSmooth_of_isSmoothPoint_openPart hP z (fun _ => Iff.rfl) hw' e)

end Prestack

end DerivedGeometry

end
