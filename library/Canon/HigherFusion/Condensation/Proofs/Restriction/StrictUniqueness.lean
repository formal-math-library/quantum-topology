import Canon.HigherFusion.Condensation.Proofs.Fibration.SliceFibration
import Canon.HigherFusion.Condensation.Proofs.Locality.CoherentInvariance
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceDwyerKan
import Canon.HigherFusion.Condensation.Proofs.Restriction.PairsEquivalence
import Canon.HigherFusion.Condensation.Proofs.Restriction.Part
import Canon.HigherFusion.Condensation.Proofs.Restriction.Reduction
import Canon.HigherFusion.Condensation.Proofs.Restriction.SlicePairs

/-!
# Uniqueness of extensions

Let monomorphisms out of `T` agree on the full subobject of exhausting components. The parts of
the slices of `T` map to the slices of the target at the two values of each object, and the pairs
of maps of slices that agree along these maps have a nerve which is equivalent to `T` and maps to
the target. On the copy of each of the two maps this is that map, so the two are homotopic.

## Main results

* `HigherFusion.Condensation.strictUniqueness_of_restriction`: uniqueness from trivial
  restriction along parts of slices.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace HigherFusion.Condensation

open Canon HigherCat HigherCat.NUpleSimplicialSpace

-- the families of targets are indexed by the index set, which is the type of objects
attribute [local implicit_reducible] FamilyOver

variable {n : ℕ} {T D : MultiSimplicialSpace.{u} (n + 1)}

/-- A monomorphism of bases gives monomorphisms of slices. -/
theorem mono_sliceMapTo (h : T ⟶ D) [Mono h] {y : (T.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
    {y' : (D.obj (op fun _ => ⦋0⦌)) _⦋0⦌} (e : (h.app _).app _ y = y') :
    Mono (sliceMapTo h e) := by
  have : ∀ c, Mono ((sliceMapTo h e).app c) := fun c => by
    have : ∀ m, Mono (((sliceMapTo h e).app c).app m) := fun m => (mono_iff_injective _).2
      fun a b hab => Subtype.ext ((mono_iff_injective ((h.app _).app m)).1 inferInstance
        (congrArg Subtype.val hab))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- Restriction along the map of slices of a monomorphism, times any diagram, is trivial over
right fibrations: it is so along both points. -/
theorem IsRightFibration.restrictsTrivially_sliceMapTo_whiskerRight
    {B E : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B} (hp : IsRightFibration p)
    (hB : IsInjectivelyFibrant B) (h : T ⟶ D) [Mono h] {y : (T.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
    {y' : (D.obj (op fun _ => ⦋0⦌)) _⦋0⦌} (e : (h.app _).app _ y = y')
    (R : MultiSimplicialSpace.{u} (n + 1)) : RestrictsTrivially p (sliceMapTo h e ▷ R) := by
  have := mono_sliceMapTo h e
  have := Bridge.mono_whiskerRight (sliceMapTo h e) R
  refine RestrictsTrivially.of_comp hp.isInjectiveFibration hB
    (hp.restrictsTrivially_slicePoint_whiskerRight hB y R) ?_
  rw [← comp_whiskerRight]
  have he : slicePoint T y ≫ sliceMapTo h e = slicePoint D y' := by
    ext k m a
    exact Subtype.ext (app_degenerateAt h e _ m)
  rw [he]
  exact hp.restrictsTrivially_slicePoint_whiskerRight hB y' R

/-- The map of slices of the identity is the identity. -/
theorem sliceMapTo_id {y : (T.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
    (e : ((𝟙 T : T ⟶ T).app _).app _ y = y) : sliceMapTo (𝟙 T) e = 𝟙 _ := by
  ext k m σ
  rfl

/-- The map from the nerve of slices commutes with reindexing. -/
theorem enrichedNerveMap_reindex_sliceNerveMap {ι ι' : Type u}
    (y : ι → (T.obj (op fun _ => ⦋0⦌)) _⦋0⦌) (r : ι' → ι) :
    enrichedNerveMap (reindexFunctor (n := n) (slices (B := T) y) r) ≫ sliceNerveMap T y =
      sliceNerveMap T fun i => y (r i) := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun s => ?_)
  let c : ComposableArrows
      (LevelCat (FamilyOver (slices (B := T) fun i => y (r i))) (laterIndex K) l)
      (K.unop 0).len := s
  refine (@app_sliceNerveMap n T T (𝟙 T) ι' ι (fun i => y (r i)) y l K c
    (c ⋙ levelFunctor (reindexFunctor (n := n) (slices (B := T) y) r) (laterIndex K) l)
    (fun _ => rfl) fun i => ?_).symm
  refine (congrArg (_ ≫ ·) (sliceMapTo_id _)).trans ((Category.comp_id _).trans ?_)
  exact ((congrArg (fun t => t ▷ _ ≫ _) (sliceMapTo_id _)).trans
    ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))).symm

/-- A commuting square of maps of nerves, after the passage to underlying morphisms. -/
theorem enrichedNerveMap_underlying_square {P P' C C' : Type u}
    [EnrichedCategory (NUpleSimplicialSpace.{u} n) P]
    [EnrichedCategory (NUpleSimplicialSpace.{u} n) P']
    [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]
    [EnrichedCategory (NUpleSimplicialSpace.{u} n) C'] {X : NUpleSimplicialSpace.{u} (n + 1)}
    {e : EnrichedFunctor (NUpleSimplicialSpace.{u} n) P' P}
    {a : EnrichedFunctor (NUpleSimplicialSpace.{u} n) P C}
    {a' : EnrichedFunctor (NUpleSimplicialSpace.{u} n) P' C'}
    {σ : enrichedNerve (n := n) C ⟶ X} {σ' : enrichedNerve (n := n) C' ⟶ X}
    (h : enrichedNerveMap e ≫ enrichedNerveMap a ≫ σ = enrichedNerveMap a' ≫ σ') :
    enrichedNerveMap (underlyingFunctor e) ≫ enrichedNerveMap (underlyingFunctor a) ≫
        enrichedNerveMap (underlyingCounit (n := n) C) ≫ σ =
      enrichedNerveMap (underlyingFunctor a') ≫
        enrichedNerveMap (underlyingCounit (n := n) C') ≫ σ' := by
  rw [← Category.assoc (enrichedNerveMap (underlyingFunctor a)),
    enrichedNerveMap_underlyingCounit_naturality, Category.assoc,
    ← Category.assoc (enrichedNerveMap (underlyingFunctor e)),
    enrichedNerveMap_underlyingCounit_naturality, Category.assoc, h, ← Category.assoc,
    ← enrichedNerveMap_underlyingCounit_naturality, Category.assoc]

section Sections

variable {ι : Type u} (S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1))))))
  (y : ι → (T.obj (op fun _ => ⦋0⦌)) _⦋0⦌) (G : ι → (T ⟶ D))
  {F : (fullSub T S : MultiSimplicialSpace.{u} (n + 1)) ⟶ D}
  (hG : ∀ i, fullSubι T S ≫ G i = F)

/-- The values of the maps at the objects of the family. -/
def valuesAt (i : ι) : (D.obj (op fun _ => ⦋0⦌)) _⦋0⦌ :=
  ((G i).app _).app _ (y i)

/-- The parts of the slices, over the target, to the slices at the values. -/
noncomputable def partToSlice (i : ι) :
    (Over.map F).obj (part S (slices y i)) ⟶ slices (valuesAt y G) i :=
  Over.homMk ((partι S (slices y i)).left ≫ sliceMapTo (G i) rfl) (by
    change ((partι S (slices y i)).left ≫ sliceMapTo (G i) rfl) ≫ sliceProj D _ =
      (part S (slices y i)).hom ≫ F
    rw [Category.assoc, sliceMapTo_sliceProj, ← hG i, ← Category.assoc (part S _).hom,
      part_hom_fullSubι, Category.assoc]
    rfl)

/-- The action of the slices on their parts over the target. -/
noncomputable abbrev partAction (F : (fullSub T S : MultiSimplicialSpace.{u} (n + 1)) ⟶ D) :
    FamilyAction (n := n) (FamilyOver (slices (B := T) y))
      fun i => (Over.map F).obj (part S (slices y i)) :=
  (FamilyAction.parts S (slices (B := T) y)).push F

/-- Restriction along the map of slices of a monomorphism is an equivalence into slices. -/
theorem isWeakEquivalence_underlying_precomp_sliceMapsTo (h : T ⟶ D) [Mono h]
    (fD : IsInjectivelyFibrant D) (hD : IsNFoldSegal (n := n + 1) D) {ι' : Type u}
    {z : ι' → (T.obj (op fun _ => ⦋0⦌)) _⦋0⦌} {z' : ι' → (D.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
    (e : ∀ i, (h.app _).app _ (z i) = z' i) (i : ι')
    (w : (D.obj (op fun _ => ⦋0⦌)) _⦋0⦌) (k : (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((underlyingSegal n).map
      (mapsAlongLevels.precomp (sliceMapsTo h e i) (sliceOver D w))).app k) :=
  isWeakEquivalence_underlying_precomp (z := sliceOver D w) (sliceMapsTo h e i)
    (isInjectiveFibration_sliceProj D w fD) fD
    (fun R => IsRightFibration.restrictsTrivially_sliceMapTo_whiskerRight (p := sliceProj D w)
      (isRightFibration_sliceProj D w fD hD.1) fD h (e i) R) k

variable [∀ i, Mono (G i)]

instance mono_partToSlice_left (i : ι) : Mono (partToSlice S y G hG i).left :=
  have := mono_sliceMapTo (G i) (y := y i) rfl
  mono_comp (partι S (slices y i)).left (sliceMapTo (G i) rfl)

include hG in
/-- Restriction along the parts into slices is an equivalence when it is along the inclusions of
the parts. -/
theorem isWeakEquivalence_underlying_precomp_partToSlice (fD : IsInjectivelyFibrant D)
    (hD : IsNFoldSegal (n := n + 1) D)
    (hres : ∀ (a i : ι) (z : (D.obj (op fun _ => ⦋0⦌)) _⦋0⦌) (k : (MultiSimplex n)ᵒᵖ),
      HigherCat.IsWeakEquivalence (((underlyingSegal n).map (mapsAlongLevels.precomp
        ((Over.map (G a)).map (partι S (slices y i))) (sliceOver D z))).app k))
    (i : ι) (z : (D.obj (op fun _ => ⦋0⦌)) _⦋0⦌) (k : (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((underlyingSegal n).map
      (mapsAlongLevels.precomp (partToSlice S y G hG i) (sliceOver D z))).app k) := by
  let e : (Over.map F).obj (part S (slices y i)) ≅
      (Over.map (G i)).obj ((Over.map (fullSubι T S)).obj (part S (slices y i))) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ ((part S (slices y i)).hom ≫ fullSubι T S) ≫ G i =
        (part S (slices y i)).hom ≫ F
      rw [Category.id_comp, Category.assoc, hG])
  have he : partToSlice S y G hG i = e.hom ≫ (Over.map (G i)).map (partι S (slices y i)) ≫
      sliceMapsTo (G i) (y := y) (y' := fun j => ((G i).app _).app _ (y j)) (fun _ => rfl) i :=
    Over.OverMorphism.ext (Category.id_comp _).symm
  have hp : mapsAlongLevels.precomp (partToSlice S y G hG i) (sliceOver D z) =
      (mapsAlongLevels.precomp (sliceMapsTo (G i) (y := y)
          (y' := fun j => ((G i).app _).app _ (y j)) (fun _ => rfl) i) (sliceOver D z) ≫
        mapsAlongLevels.precomp ((Over.map (G i)).map (partι S (slices y i))) (sliceOver D z)) ≫
      mapsAlongLevels.precomp e.hom (sliceOver D z) :=
    (congrArg (fun t => mapsAlongLevels.precomp t (sliceOver D z)) he).trans
      ((mapsAlongLevels.precomp_comp _ _ _).trans
        (congrArg (· ≫ _) (mapsAlongLevels.precomp_comp _ _ _)))
  rw [hp]
  have : IsIso (mapsAlongLevels.precomp e.hom (sliceOver D z)) :=
    ⟨mapsAlongLevels.precomp e.inv (sliceOver D z),
      by rw [← mapsAlongLevels.precomp_comp, e.inv_hom_id, mapsAlongLevels.precomp_id],
      by rw [← mapsAlongLevels.precomp_comp, e.hom_inv_id, mapsAlongLevels.precomp_id]⟩
  have hcomp : ∀ {P Q R O : NUpleSimplicialSpace.{u} n} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ O),
      HigherCat.IsWeakEquivalence (((underlyingSegal n).map a).app k) →
      HigherCat.IsWeakEquivalence (((underlyingSegal n).map b).app k) → IsIso c →
      HigherCat.IsWeakEquivalence (((underlyingSegal n).map ((a ≫ b) ≫ c)).app k) :=
    fun a b c ha hb hc => by
      rw [Functor.map_comp, Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app]
      exact (ha.comp hb).comp (isWeakEquivalence_of_isIso _)
  exact hcomp _ _ _ (isWeakEquivalence_underlying_precomp_sliceMapsTo (G i) fD hD _ i z k)
    (hres i i z k) inferInstance

variable {ι' : Type u} (r : ι' → ι) {h : T ⟶ D} (hr : ∀ i, G (r i) = h)

omit [∀ i, Mono (G i)] in
include hr in
/-- The map `h` takes the objects of the subfamily to their values. -/
theorem app_eq_valuesAt (i : ι') : (h.app _).app _ (y (r i)) = valuesAt y G (r i) := by
  rw [valuesAt, hr]

/-- The action of the slices of the subfamily on themselves over the target. -/
noncomputable abbrev subAction (h : T ⟶ D) :
    FamilyAction (n := n) (FamilyOver (slices (B := T) fun i => y (r i)))
      fun i => (Over.map h).obj (slices (B := T) (fun i => y (r i)) i) :=
  (FamilyAction.self (n := n) (slices (B := T) fun i => y (r i))).push h

/-- The maps of slices of the subfamily. -/
noncomputable abbrev subMaps (i : ι') :
    (Over.map h).obj (slices (B := T) (fun i => y (r i)) i) ⟶
      slices (B := D) (fun i => valuesAt y G (r i)) i :=
  sliceMapsTo h (y := fun i => y (r i)) (y' := fun i => valuesAt y G (r i))
    (app_eq_valuesAt y G r hr) i

/-- The pairs along the map of slices of `h`, in the pairs along the parts. -/
noncomputable def slicePairsToPartPairs :
    EnrichedFunctor (NUpleSimplicialSpace.{u} n)
      (Pairs (subAction (n := n) y r h) (subMaps y G r hr))
      (Pairs (partAction S y F) (partToSlice S y G hG)) where
  obj i := r i
  map i j := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    ext k l p
    refine Subtype.ext ?_
    have hp := congrArg (fun t => ((t.app k).app l p).1) (pullback.condition
      (f := (subAction (n := n) y r h).map i j ≫
        mapsAlongLevels.postcomp _ (subMaps y G r hr j))
      (g := mapsAlongLevels.precomp (subMaps y G r hr i)
        (slices (B := D) (fun i => valuesAt y G (r i)) j)))
    have hs : ∀ i, sliceMapTo (G (r i)) (y := y (r i)) rfl =
        sliceMapTo h (y := y (r i)) (y' := valuesAt y G (r i)) (app_eq_valuesAt y G r hr i) := by
      intro i
      cases hr i
      rfl
    change ((mapsAlongLevels.restrictAlong S (slices y (r i)) (slices y (r j))).app _ _).1 ≫
        (partι S (slices y (r j))).left ≫ sliceMapTo (G (r j)) rfl =
      ((partι S (slices y (r i))).left ≫ sliceMapTo (G (r i)) rfl) ▷ _ ≫ _
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (mapsAlongLevels.restrictAlong_partι S _ _ _))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [hs i, hs j]
    refine Eq.trans ?_ ((congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans
      (Category.assoc _ _ _)).symm
    exact congrArg (_ ≫ ·) hp)
  map_id i := by
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))
  map_comp i j l := by
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullback.lift_fst _ _ _))).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
      rw [← Category.assoc, tensorHom_comp_tensorHom, pullback.lift_fst, pullback.lift_fst]
      rfl
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd _ _ _))).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm)
      rw [← Category.assoc, tensorHom_comp_tensorHom, pullback.lift_snd, pullback.lift_snd]

omit [∀ i, Mono (G i)] in
/-- The section lies over the copy of the slices of `T`. -/
theorem slicePairsToPartPairs_fst :
    enrichedNerveMap (slicePairsToPartPairs S y G hG r hr) ≫
        enrichedNerveMap (Pairs.fstFunctor (partAction S y F) (partToSlice S y G hG)) ≫
          sliceNerveMap T y =
      enrichedNerveMap (Pairs.fstFunctor (subAction (n := n) y r h) (subMaps y G r hr)) ≫
        sliceNerveMap T fun i => y (r i) := by
  rw [← enrichedNerveMap_reindex_sliceNerveMap y r, ← Category.assoc, ← Category.assoc,
    ← enrichedNerveMap_comp, ← enrichedNerveMap_comp]
  refine congrArg (· ≫ _) (enrichedNerveMap_congr _ fun k l => Functor.hext (fun _ => rfl)
    fun i j f => heq_of_eq ?_)
  have e : (slicePairsToPartPairs S y G hG r hr).map i j ≫ pullback.fst _ _ = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e k) l) f

omit [∀ i, Mono (G i)] in
/-- The section lies over the slices at the values. -/
theorem slicePairsToPartPairs_snd :
    enrichedNerveMap (slicePairsToPartPairs S y G hG r hr) ≫
        enrichedNerveMap (Pairs.sndFunctor (partAction S y F) (partToSlice S y G hG)) ≫
          sliceNerveMap D (valuesAt y G) =
      enrichedNerveMap (Pairs.sndFunctor (subAction (n := n) y r h) (subMaps y G r hr)) ≫
        sliceNerveMap D fun i => valuesAt y G (r i) := by
  rw [← enrichedNerveMap_reindex_sliceNerveMap (valuesAt y G) r, ← Category.assoc,
    ← Category.assoc, ← enrichedNerveMap_comp, ← enrichedNerveMap_comp]
  refine congrArg (· ≫ _) (enrichedNerveMap_congr _ fun k l => Functor.hext (fun _ => rfl)
    fun i j f => heq_of_eq ?_)
  have e : (slicePairsToPartPairs S y G hG r hr).map i j ≫ pullback.snd _ _ = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e k) l) f

end Sections

/-- **Uniqueness from trivial restriction along parts of slices.** -/
theorem strictUniqueness_of_restriction
    (hres : ∀ (T B : MultiSimplicialSpace.{u} (n + 1))
      (S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1)))))),
      IsCompleteNFoldSegal (n := n + 1) T → IsInjectivelyFibrant T →
      IsCompleteNFoldSegal (n := n + 1) B → IsInjectivelyFibrant B →
      IsLocallyCondensationComplete (n := n) B →
      (∀ t : NUpleSimplicialSpace.Obj (n := n + 1) T,
        ∃ s, SSet.π₀.mk s ∈ S ∧ Condenses (n := n + 1) T s t) →
      ∀ (h : T ⟶ B) (z : NUpleSimplicialSpace.Obj (n := n + 1) B)
        (t : NUpleSimplicialSpace.Obj (n := n + 1) T) (k : (MultiSimplex n)ᵒᵖ),
        HigherCat.IsWeakEquivalence (((underlyingSegal n).map (mapsAlongLevels.precomp
          ((Over.map h).map (partι S (sliceOver T t))) (sliceOver B z))).app k)) :
    StrictUniqueness.{u} n := by
  intro T D S hT fT hD fD lD hS G₁ G₂ m₁ m₂ hG
  let J : Type u := T.Obj × ULift.{u} Bool
  let G : J → ((T : MultiSimplicialSpace.{u} (n + 1)) ⟶ D) := fun i => bif i.2.down then G₁ else G₂
  let y : J → T.Obj := fun i => i.1
  let F : (fullSub T S : MultiSimplicialSpace.{u} (n + 1)) ⟶ D := fullSubι T S ≫ G₁
  have hGF : ∀ i, fullSubι T S ≫ G i = F := by
    rintro ⟨t, ⟨_ | _⟩⟩
    exacts [hG.symm, rfl]
  have : ∀ i, Mono (G i) := by
    rintro ⟨t, ⟨_ | _⟩⟩
    exacts [m₂, m₁]
  let φ := partAction S y F
  let s := partToSlice S y G hGF
  have fS : ∀ {B : MultiSimplicialSpace.{u} (n + 1)}, IsInjectivelyFibrant B →
      ∀ z, IsInjectiveFibration (sliceOver B z).hom := fun hB z =>
    isInjectiveFibration_sliceProj _ z hB
  have kC : ∀ {ι : Type u} (z : ι → T.Obj) (i j : FamilyOver (slices (B := T) z)) k,
      SSet.KanComplex ((enrichedHom (n := n) i j).obj k) := fun z i j k =>
    kanComplex_mapsAlongLevels_obj (x := slices (B := T) z i) (fS fT (z j)) fT k
  have hCS : ∀ {ι : Type u} (z : ι → T.Obj) (i j : FamilyOver (slices (B := T) z)),
      IsNFoldSegal ((underlyingSegal n).obj (enrichedHom (n := n) i j)) := fun z i j =>
    isNFoldSegal_underlyingSegal n _ (kC z i j)
      (isNFoldSegal_mapsAlongLevels_slice (z i) (z j) fT hT.1.1 hT.1).1
  have hs : ∀ i j k, HigherCat.IsWeakEquivalence
      (((underlyingSegal n).map (mapsAlongLevels.precomp (s i) (slices (valuesAt y G) j))).app k) :=
    fun i j k => isWeakEquivalence_underlying_precomp_partToSlice S y G hGF fD hD.1
      (fun a i z k => hres T D S hT fT hD fD lD hS (G a) z (y i) k) i _ k
  let N := enrichedNerve (n := n) (Underlying (n := n) (Pairs φ s))
  let π : N ⟶ T := enrichedNerveMap (underlyingFunctor (Pairs.fstFunctor φ s)) ≫
    enrichedNerveMap (underlyingCounit (n := n) (FamilyOver (slices (B := T) y))) ≫
      sliceNerveMap T y
  let Ψ : N ⟶ D := enrichedNerveMap (underlyingFunctor (Pairs.sndFunctor φ s)) ≫
    enrichedNerveMap (underlyingCounit (n := n) (FamilyOver (slices (B := D) (valuesAt y G)))) ≫
      sliceNerveMap D (valuesAt y G)
  have hN : IsNFoldSegal N :=
    Pairs.isNFoldSegal_enrichedNerve φ s (fun j => fS fD _) fD (kC y) (hCS y) hs
  have hπ : IsDwyerKanEquivalence π :=
    (Pairs.isDwyerKanEquivalence_fstFunctor φ s
      (fun j => fS fD _) fD (kC y) hs).comp_of_isNFoldSegal
      (isDwyerKanEquivalence_sliceNerveMap fT hT.1 fun t =>
        ⟨(t, ⟨true⟩), isEquivalentObj_self T t⟩) hT.1
  have bπ := (isWeakEquivalence_precomp_of_isDwyerKanEquivalence hπ hN hT.1 hD).bijective_mapπ₀
  -- on the copy of either map the comparison is that map
  have key : ∀ b : Bool,
      SSet.π₀.mk (coherentNat.ofNatTrans Ψ) =
        SSet.π₀.mk (coherentNat.ofNatTrans (π ≫ bif b then G₁ else G₂)) := by
    intro b
    let r : T.Obj → J := fun t => (t, ⟨b⟩)
    let g : (T : MultiSimplicialSpace.{u} (n + 1)) ⟶ D := bif b then G₁ else G₂
    have : Mono g := by
      cases b
      exacts [m₂, m₁]
    let φ' := subAction (n := n) y r g
    let s' := subMaps y G r (h := g) fun _ => rfl
    let e := slicePairsToPartPairs S y G hGF r (h := g) fun _ => rfl
    let N' := enrichedNerve (n := n) (Underlying (n := n) (Pairs φ' s'))
    have hs' : ∀ i j k, HigherCat.IsWeakEquivalence (((underlyingSegal n).map
        (mapsAlongLevels.precomp (s' i) (slices (fun t => valuesAt y G (r t)) j))).app k) :=
      fun i j k => isWeakEquivalence_underlying_precomp_sliceMapsTo g fD hD.1 _ i _ k
    have : ∀ t, Mono (s' t).left := fun t => mono_sliceMapTo g rfl
    have hN' : IsNFoldSegal N' :=
      Pairs.isNFoldSegal_enrichedNerve φ' s' (fun j => fS fD _) fD (kC _) (hCS _) hs'
    have hπ' : enrichedNerveMap (underlyingFunctor e) ≫ π =
        enrichedNerveMap (underlyingFunctor (Pairs.fstFunctor φ' s')) ≫
          enrichedNerveMap (underlyingCounit (n := n)
            (FamilyOver (slices (B := T) fun t : T.Obj => t))) ≫
          sliceNerveMap T fun t => t :=
      enrichedNerveMap_underlying_square (slicePairsToPartPairs_fst S y G hGF r (h := g) _)
    have hΨ : enrichedNerveMap (underlyingFunctor e) ≫ Ψ =
        enrichedNerveMap (underlyingFunctor e) ≫ π ≫ g := by
      refine (enrichedNerveMap_underlying_square
        (slicePairsToPartPairs_snd S y G hGF r (h := g) fun _ => rfl)).trans
          ((sliceNerveMap_pairs_underlying g (app_eq_valuesAt y G r (h := g) fun _ => rfl) φ'
            fun _ _ _ _ _ => rfl).symm.trans ?_)
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ g) hπ'.symm)).trans (Category.assoc _ _ _)
    have hDK : IsDwyerKanEquivalence (enrichedNerveMap (underlyingFunctor e) ≫ π) := by
      rw [hπ']
      exact (Pairs.isDwyerKanEquivalence_fstFunctor φ' s' (fun j => fS fD _) fD (kC _)
        hs').comp_of_isNFoldSegal (isDwyerKanEquivalence_sliceNerveMap fT hT.1 fun t =>
          ⟨t, isEquivalentObj_self T t⟩) hT.1
    have he := (isWeakEquivalence_precomp_of_isDwyerKanEquivalence hDK hN' hT.1 hD).bijective_mapπ₀
    rw [coherentNat.precomp_comp] at he
    have bπe : Function.Injective
        (SSet.mapπ₀ (coherentNat.precomp (enrichedNerveMap (underlyingFunctor e)) D)) := by
      intro c d hcd
      obtain ⟨c', rfl⟩ := bπ.2 c
      obtain ⟨d', rfl⟩ := bπ.2 d
      rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply] at hcd
      rw [he.1 hcd]
    apply bπe
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
      coherentNat.precomp_ofNatTrans, hΨ]
  refine (isWeakEquivalence_ofMapSpace T fD).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ofMapSpace_ofHom, ofMapSpace_ofHom]
  apply bπ.1
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
    coherentNat.precomp_ofNatTrans]
  exact (key true).symm.trans (key false)

end HigherFusion.Condensation
