/-
The maps of little cubes covered by boxes inside given ones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SingularCover
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SliceColimit
import Canon.Bridge.Proofs.InfinityCat.ThinNerve
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.BoxMaps
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.SectionCover
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexMap

/-!
# The maps of little cubes covered by boxes inside given ones

The families of boxes separating given anchors have intersections, and every configuration of
anchors lies in one of them.  So the maps into a vertex whose anchors, read along a partial
injection, are fixed anchors in all the families are covered by the maps which factor through
the morphisms of the families.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.sepArrows`: the arrows of the separating families.
* `FieldTheoryResults.DefectTriple.isWeakEquivalence_snd_fibreParts`
-/

open CategoryTheory Simplicial Opposite CoherentNerve HomotopicalAlgebra Limits Set Topology
open SSet.modelCategoryQuillen SSet.coneSlice InfinityCat
open CartesianMonoidalCategory (fst snd)

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-! ### Pointwise descriptions of singular simplices -/

section

variable {A B : TopCat.{0}}

/-- The vertex of a point. -/
abbrev singVertex (q : A) : (TopCat.toSSet.obj A) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm q

theorem mem_preimage_singVertex (a : A ⟶ B) (q : B) {m : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj A).obj m) :
    σ ∈ ((SSet.Subcomplex.ofSimplex (singVertex q)).preimage (TopCat.toSSet.map a)).obj m ↔
      ∀ t, a (TopCat.toSSetObjEquiv A m σ t) = q := by
  have hv : ∀ (g : m.unop ⟶ ⦋0⦌) t, TopCat.toSSetObjEquiv B m
      ((TopCat.toSSet.obj B).map g.op (singVertex q)) t = q := fun g t => by
    show TopCat.toSSetObjEquiv B (op ⦋0⦌) (singVertex q) (stdSimplex.map g t) = q
    exact (congrArg _ (Subsingleton.elim _ _)).trans (TopCat.toSSetObj₀Equiv.apply_symm_apply q)
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).trans ⟨fun ⟨g, hg⟩ t => ?_, fun h => ?_⟩
  · show TopCat.toSSetObjEquiv B m ((TopCat.toSSet.map a).app m σ) t = q
    rw [← hg]
    exact hv g t
  · refine ⟨SimplexCategory.const _ _ 0, (TopCat.toSSetObjEquiv B m).injective
      (ContinuousMap.ext fun t => (hv _ t).trans (h t).symm)⟩

theorem toSSetObjEquiv_map_apply (e : A ⟶ B) {m : SimplexCategoryᵒᵖ}
    (τ : (TopCat.toSSet.obj A).obj m) (t) :
    TopCat.toSSetObjEquiv B m ((TopCat.toSSet.map e).app m τ) t =
      e (TopCat.toSSetObjEquiv A m τ t) :=
  rfl

theorem mem_range_toSSet_map (e : A ⟶ B) (he : IsEmbedding e) {m : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj B).obj m) :
    σ ∈ (SSet.Subcomplex.range (TopCat.toSSet.map e)).obj m ↔
      ∀ t, TopCat.toSSetObjEquiv B m σ t ∈ Set.range e := by
  refine ⟨fun ⟨τ, hτ⟩ t => ⟨TopCat.toSSetObjEquiv A m τ t, by rw [← hτ]; rfl⟩, fun h => ?_⟩
  choose a ha using h
  refine ⟨(TopCat.toSSetObjEquiv A m).symm ⟨a, he.continuous_iff.2 ?_⟩,
    (TopCat.toSSetObjEquiv B m).injective (ContinuousMap.ext fun t => ?_)⟩
  · exact (TopCat.toSSetObjEquiv B m σ).continuous.congr fun t => (ha t).symm
  · rw [toSSetObjEquiv_map_apply, Equiv.apply_symm_apply]
    exact ha t

theorem apply_toSSetObjEquiv_of_comp_eq {K : SSet.{0}} {g : K ⟶ TopCat.toSSet.obj A} {e : A ⟶ B}
    {h : K ⟶ TopCat.toSSet.obj B} (w : g ≫ TopCat.toSSet.map e = h) {m : SimplexCategoryᵒᵖ}
    (s : K.obj m) (t) :
    e (TopCat.toSSetObjEquiv A m (g.app m s) t) = TopCat.toSSetObjEquiv B m (h.app m s) t := by
  subst w
  rfl

theorem mono_toSSet_map (e : A ⟶ B) (he : Function.Injective e) : Mono (TopCat.toSSet.map e) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun m => (mono_iff_injective _).2 fun σ τ h => ?_
  refine (TopCat.toSSetObjEquiv A m).injective (ContinuousMap.ext fun t => he ?_)
  exact congrArg (fun x => TopCat.toSSetObjEquiv B m x t) h

end

variable {d : ℕ} {y : (SimplicialNerve (CubeFam d)) _⦋0⦌} {P : Fin (cubeCount y) → RectEmb d}
  {w : ℕ} {p : Anchors (Fin w) (boxUnion P)}

theorem isEmbedding_anchorsIncl {m : ℕ} {V V' : Set (Fin d → ℝ)} (h : V' ⊆ V) :
    IsEmbedding (anchorsIncl (ι := Fin m) h) :=
  IsEmbedding.of_comp (anchorsIncl h).continuous continuous_subtype_val IsEmbedding.subtypeVal

variable (p) in
/-- The families of boxes separating given anchors. -/
abbrev SepBoxes : Type := {R : BoxRefinement P // R.Separates p.1}

/-- The family at a vertex of the nerve of the separating families. -/
abbrev boxesAt (t : (nerve (SepBoxes p)) _⦋0⦌) : BoxRefinement P := (t.obj 0).1

variable (p) in
/-- The arrows of the separating families. -/
abbrev sepArrows (t : (nerve (SepBoxes p)) _⦋0⦌) : Arrow (point (C := CubeFam d) y) :=
  (boxesAt t).arrow

theorem boxesAt_mono (e : (nerve (SepBoxes p)) _⦋1⦌) :
    boxesAt ((nerve (SepBoxes p)).δ 1 e) ≤ boxesAt ((nerve (SepBoxes p)).δ 0 e) :=
  (leOfHom (e.map' 0 1) : e.obj 0 ≤ e.obj 1)

variable (hP : AreDisjointBoxes P)

include hP in
theorem factorPart_arrow_mono {R R' : BoxRefinement P} (h : R ≤ R') (A : CubeFam d) :
    factorPart R.arrow A ≤ factorPart R'.arrow A := by
  obtain ⟨g, hg⟩ := BoxRefinement.exists_comp_toHom hP h
  rintro L - ⟨f, rfl⟩
  refine ⟨sComp f (constSimplex (show R.source ⟶ R'.source from g) L), ?_⟩
  refine (TopCat.toSSetObjEquiv (TopCat.of (A ⟶ point (C := CubeFam d) y)) L).injective
    (ContinuousMap.ext fun t => (R'.toSSetObjEquiv_sComp_toHom _ t).trans
      (Eq.trans ?_ (R.toSSetObjEquiv_sComp_toHom f t).symm))
  refine (congrArg (fun u : A ⟶ R'.source => CubeFam.Hom.comp u R'.toHom)
    ((CubeFam.toSSetObjEquiv_sComp f _ t).trans (congrArg (_ ≫ ·)
      (CubeFam.toSSetObjEquiv_constSimplex (show R.source ⟶ R'.source from g) L t)))).trans ?_
  rw [← hg]
  exact CubeFam.Hom.comp_assoc _ g R'.toHom

include hP in
theorem isGrowing_sepArrows : IsGrowing (sepArrows p) :=
  isGrowing_of_factorPart_le fun e A => factorPart_arrow_mono hP (boxesAt_mono e) A

/-- The anchors in the boxes of a family. -/
def coveredAnchors (R : BoxRefinement P) (m : ℕ) : Set (Anchors (Fin m) (boxUnion P)) :=
  {c | ∀ j y, c.1 j = Sum.inr y → y ∈ boxUnion R.box}

theorem coveredAnchors_mono {R R' : BoxRefinement P} (h : R ≤ R') (m : ℕ) :
    coveredAnchors R m ⊆ coveredAnchors R' m := fun _ hc j y hy => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hc j y hy)
  obtain ⟨i', hi'⟩ := h i
  exact mem_iUnion.2 ⟨i', hi' hi⟩

theorem range_anchorsIncl (R : BoxRefinement P) (m : ℕ) :
    Set.range (anchorsIncl (ι := Fin m) R.boxUnion_subset) = coveredAnchors R m :=
  Set.ext fun c => ⟨fun ⟨a, ha⟩ => ha ▸ a.2.1, fun h => ⟨⟨c.1, h, c.2.2⟩, rfl⟩⟩

theorem isOpen_coveredAnchors (R : BoxRefinement P) (m : ℕ) :
    IsOpen (coveredAnchors R m) := by
  have e : coveredAnchors R m = ⋂ j, (fun c : Anchors (Fin m) (boxUnion P) => c.1 j) ⁻¹'
      (Set.range Sum.inl ∪ Sum.inr '' boxUnion R.box) := by
    ext c
    simp only [coveredAnchors, mem_iInter, mem_preimage, Set.mem_union]
    refine ⟨fun h j => ?_, fun h j y hy => ?_⟩
    · rcases hc : c.1 j with u | y
      · exact Or.inl ⟨u, rfl⟩
      · exact Or.inr ⟨y, h j y hc, rfl⟩
    · rcases h j with ⟨u, hu⟩ | ⟨y', hy', e⟩
      · exact absurd (hu.trans hy) Sum.inl_ne_inr
      · exact Sum.inr.inj (e.trans hy) ▸ hy'
  rw [e]
  exact isOpen_iInter_of_finite fun j => (isOpen_range_inl.union
    (isOpenMap_inr _ (isOpen_boxUnion R.box))).preimage
      ((continuous_apply j).comp continuous_subtype_val)

include hP in
/-- Some family separating the given anchors covers any further ones. -/
theorem exists_sepBoxes_covering {m : ℕ} (c : Anchors (Fin m) (boxUnion P)) :
    ∃ R : SepBoxes p, c ∈ coveredAnchors R.1 m := by
  classical
  let S := {z : Fin d → ℝ // (∃ j, p.1 j = Sum.inr z) ∨ ∃ j, c.1 j = Sum.inr z}
  have : Finite S := Finite.of_injective (fun s : S =>
      (if h : ∃ j, p.1 j = Sum.inr s.1 then Sum.inl h.choose
        else Sum.inr (s.2.resolve_left h).choose : Fin w ⊕ Fin m)) fun s s' h => by
    dsimp only at h
    split_ifs at h with h₁ h₂ h₂
    · exact Subtype.ext (Sum.inr.inj
        (h₁.choose_spec.symm.trans ((congrArg p.1 (Sum.inl.inj h)).trans h₂.choose_spec)))
    · exact Subtype.ext (Sum.inr.inj
        ((s.2.resolve_left h₁).choose_spec.symm.trans
          ((congrArg c.1 (Sum.inr.inj h)).trans (s'.2.resolve_left h₂).choose_spec)))
  have := Fintype.ofFinite S
  let e := Fintype.equivFin S
  let q : Anchors (Fin (Fintype.card S)) (boxUnion P) :=
    ⟨fun i => Sum.inr (e.symm i).1, fun i z hz => by
      rcases (e.symm i).2 with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact Sum.inr.inj hz ▸ p.2.1 j _ hj
      · exact Sum.inr.inj hz ▸ c.2.1 j _ hj,
    fun i i' z hz hz' => e.symm.injective (Subtype.ext (Sum.inr.inj (hz.trans hz'.symm)))⟩
  obtain ⟨R, hR⟩ := BoxRefinement.exists_separates hP q
  have hq : ∀ s : S, q.1 (e s) = Sum.inr s.1 := fun s => by
    show Sum.inr (e.symm (e s)).1 = _
    rw [Equiv.symm_apply_apply]
  refine ⟨⟨R, fun j z hj => hR.1 _ z (hq ⟨z, Or.inl ⟨j, hj⟩⟩),
    fun j j' z z' i hj hj' hi hi' => ?_⟩, fun j z hj => hR.1 _ z (hq ⟨z, Or.inr ⟨j, hj⟩⟩)⟩
  have e' := congrArg Subtype.val (e.injective (hR.2 _ _ z z' i (hq ⟨z, Or.inl ⟨j, hj⟩⟩)
    (hq ⟨z', Or.inl ⟨j', hj'⟩⟩) hi hi'))
  obtain rfl : z = z' := e'
  exact p.2.2 j j' z hj hj'

include hP in
/-- A space of anchors is covered by its parts in the separating families. -/
theorem isWeakEquivalence_snd_coveredAnchors {m : ℕ} (X : Set (Anchors (Fin m) (boxUnion P))) :
    Canon.IsWeakEquivalence ((SSet.mappingSimplex fun t : (nerve (SepBoxes p)) _⦋0⦌ =>
      TopCat.singPart (TopCat.of X) (Subtype.val ⁻¹' coveredAnchors (boxesAt t) m)).ι ≫
        snd _ (TopCat.toSSet.obj (TopCat.of X))) := by
  refine TopCat.isWeakEquivalence_snd_singPart_cover _
    (fun t => (isOpen_coveredAnchors _ m).preimage continuous_subtype_val) (fun c => ?_)
    fun K _ ⟨t, ht⟩ => ?_
  · obtain ⟨R, hR⟩ := exists_sepBoxes_covering (p := p) hP c.1
    exact ⟨nerveEquiv.symm R, hR⟩
  · let Q : Set (SepBoxes p) := {R | K ⊆ Subtype.val ⁻¹' coveredAnchors R.1 m}
    let R₀ : SepBoxes p := t.obj 0
    let G : Q → Q := fun R => ⟨⟨R.1.1.meet R₀.1, R.1.2.meet R₀.2⟩, fun c hc j y hy =>
      BoxRefinement.inter_subset_boxUnion_meet _ _ ⟨R.2 hc j y hy, ht hc j y hy⟩⟩
    have h : Canon.IsWeakEquivalence (terminal.from (nerve Q)) :=
      SSet.isWeakEquivalence_terminalFrom_nerve_of_choice G ⟨R₀, ht⟩
        (fun R => ⟨CategoryTheory.homOfLE
          (show R.1.1.meet R₀.1 ≤ R.1.1 from BoxRefinement.meet_le_left _ _)⟩)
        (fun R => ⟨CategoryTheory.homOfLE
          (show R.1.1.meet R₀.1 ≤ R₀.1 from BoxRefinement.meet_le_right _ _)⟩)
        fun {R R'} f => ⟨CategoryTheory.homOfLE (show R.1.1.meet R₀.1 ≤ R'.1.1.meet R₀.1 from
          BoxRefinement.meet_mono _ ((leOfHom f : R ≤ R') : R.1.1 ≤ R'.1.1))⟩
    let e : nerve Q ≅ ((nerve (SepBoxes p)).fullSubcomplex_o fun t =>
        K ⊆ Subtype.val ⁻¹' coveredAnchors (boxesAt t) m : SSet.{0}) :=
      { hom :=
          { app := fun l => ↾fun x =>
              ⟨(nerveMap (Subtype.mono_coe (· ∈ Q)).functor).app l x, fun i => (x.obj i).2⟩
            naturality := fun _ _ _ => rfl }
        inv :=
          { app := fun _ => ↾fun x =>
              Monotone.functor (f := fun i => (⟨x.1.obj i, x.2 i⟩ : Q))
                fun _ _ hij => leOfHom (x.1.map (CategoryTheory.homOfLE hij))
            naturality := fun _ _ _ => rfl } }
    have : IsIso e.inv := e.isIso_inv
    have := (Canon.IsWeakEquivalence.of_isIso e.inv).comp h
    rwa [terminal.comp_from] at this

theorem reindexAnchors_eq_iff {ι κ : Type*} {V V' : Set (Fin d → ℝ)} (φ : ι → Option κ)
    (hφ : ∀ i i' a, φ i = some a → φ i' = some a → i = i') (h : V' ⊆ V) (q' : Anchors ι V')
    (q : Anchors ι V) (hq : q'.1 = q.1) (c : Anchors κ V') :
    reindexAnchors φ hφ V' c = q' ↔ reindexAnchors φ hφ V (anchorsIncl h c) = q := by
  rw [Subtype.ext_iff, Subtype.ext_iff, hq]
  rfl

variable {z : (SimplicialNerve (CubeFam d)) _⦋0⦌} (x : Fin (cubeCount z) → openCube d)
  {w' : ℕ} (φ : Fin w' → Option (Fin (cubeCount z)))
  (hφ : ∀ i i' a, φ i = some a → φ i' = some a → i = i') (q : Anchors (Fin w') (boxUnion P))

/-- The maps with given anchors along a partial injection. -/
abbrev fibreMaps : (homSpace z y).Subcomplex :=
  (SSet.Subcomplex.ofSimplex (singVertex (A := TopCat.of (Anchors (Fin w') (boxUnion P)))
    q)).preimage
    (anchorsMap x hP ≫ TopCat.toSSet.map (TopCat.ofHom (reindexAnchors φ hφ (boxUnion P))))

include hP in
/-- The maps with given anchors, in every separating family, are covered by those through the
morphisms of the families. -/
theorem isWeakEquivalence_snd_fibreParts
    (hq : ∀ R : SepBoxes p, q ∈ coveredAnchors R.1 w') :
    Canon.IsWeakEquivalence ((SSet.mappingSimplex fun t : (nerve (SepBoxes p)) _⦋0⦌ =>
      (upPart.{0} (factorPart (sepArrows p t) (point z))).preimage
        (fibreMaps hP x φ hφ q).ι).ι ≫ snd _ (fibreMaps hP x φ hφ q : SSet.{0})) := by
  let V := boxUnion P
  let A := TopCat.of (Anchors (Fin (cubeCount z)) V)
  let ρ₀ : A ⟶ TopCat.of (Anchors (Fin w') V) := TopCat.ofHom (reindexAnchors φ hφ V)
  let X : Set (Anchors (Fin (cubeCount z)) V) := {c | reindexAnchors φ hφ V c = q}
  let e : TopCat.of X ⟶ A := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have he : IsEmbedding e := IsEmbedding.subtypeVal
  have := mono_toSSet_map e he.injective
  let η := anchorsMap x hP
  let ρ := TopCat.toSSet.map ρ₀
  let Pr :=
    (SSet.Subcomplex.ofSimplex (singVertex (A := TopCat.of (Anchors (Fin w') V)) q)).preimage ρ
  let K := fibreMaps hP x φ hφ q
  have : Fibration ρ := Export.SingularFibration.fibration_toSSet_map ρ₀
    (isSerreFibration_reindexAnchors φ hφ (isOpen_boxUnion P))
  have : Fibration η := fibration_anchorsMap x hP
  have hX : SSet.Subcomplex.range (TopCat.toSSet.map e) = Pr :=
    Subfunctor.ext (funext fun m => Set.ext fun σ => (mem_range_toSSet_map e he σ).trans
      (Iff.trans (forall_congr' fun t => ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩)
        (mem_preimage_singVertex ρ₀ q σ).symm))
  have hK : SSet.Subcomplex.range (K.ι ≫ η) ≤ SSet.Subcomplex.range (TopCat.toSSet.map e) := by
    rw [hX]
    rintro m - ⟨s, rfl⟩
    exact s.2
  let g : (K : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of X) :=
    SSet.Subcomplex.lift (K.ι ≫ η) hK ≫ inv (SSet.Subcomplex.toRange (TopCat.toSSet.map e))
  have hg : g ≫ TopCat.toSSet.map e = K.ι ≫ η := by
    rw [Category.assoc, show inv (SSet.Subcomplex.toRange (TopCat.toSSet.map e)) ≫
        TopCat.toSSet.map e = (SSet.Subcomplex.range (TopCat.toSSet.map e)).ι from
      (IsIso.inv_comp_eq _).2 (SSet.Subcomplex.toRange_ι _).symm, SSet.Subcomplex.lift_ι]
  have hgw : Canon.IsWeakEquivalence g := by
    refine Canon.IsWeakEquivalence.of_range_eq (m := η) (j := (Pr.preimage η).ι) (i := Pr.ι)
      (j' := K.ι) (i' := TopCat.toSSet.map e) rfl ?_
      (SSet.Subcomplex.fromPreimage_ι _ _) hg
      (Canon.IsWeakEquivalence.fromPreimage_ofSimplex (f := ρ) (g := η ≫ ρ) rfl
        (isWeakEquivalence_anchorsMap x hP) _)
    rw [hX]
    exact Subfunctor.range_ι _
  have hpt : ∀ {m : SimplexCategoryᵒᵖ} (s : (K : SSet.{0}).obj m) (t),
      (TopCat.toSSetObjEquiv (TopCat.of X) m (g.app m s) t).1 =
        TopCat.toSSetObjEquiv A m (η.app m s.1) t := fun {m} s t =>
    apply_toSSetObjEquiv_of_comp_eq hg s t
  refine (SSet.mappingSimplex.isWeakEquivalence_snd_iff_of_map (g := g)
    (F := fun t => TopCat.singPart (TopCat.of X)
      (Subtype.val ⁻¹' coveredAnchors (boxesAt t) (cubeCount z)))
    (fun t m s hs p => ?_) (fun e m s hs => factorPart_arrow_mono hP (boxesAt_mono e) _ _ hs)
    (fun e => TopCat.singPart_mono (preimage_mono (coveredAnchors_mono (boxesAt_mono e) _)))
    hgw fun t => ?_).2 (isWeakEquivalence_snd_coveredAnchors hP X)
  · let R := boxesAt t
    show (TopCat.toSSetObjEquiv (TopCat.of X) m (g.app m s) p).1 ∈ coveredAnchors R _
    rw [hpt, ← range_anchorsIncl]
    refine ⟨TopCat.toSSetObjEquiv _ m ((R.partAnchors x).app m ⟨s.1, hs⟩) p, ?_⟩
    exact congrArg (fun v => TopCat.toSSetObjEquiv A m v p)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (R.partAnchors_incl x hP) m) ⟨s.1, hs⟩)
  · let R := boxesAt t
    let qR : Anchors (Fin w') (boxUnion R.box) := ⟨q.1, hq (t.obj 0), q.2.2⟩
    let iR : TopCat.of (Anchors (Fin (cubeCount z)) (boxUnion R.box)) ⟶ A :=
      TopCat.ofHom (anchorsIncl R.boxUnion_subset)
    let ρR₀ : TopCat.of (Anchors (Fin (cubeCount z)) (boxUnion R.box)) ⟶
        TopCat.of (Anchors (Fin w') (boxUnion R.box)) :=
      TopCat.ofHom (reindexAnchors φ hφ (boxUnion R.box))
    have : Fibration (TopCat.toSSet.map ρR₀) := Export.SingularFibration.fibration_toSSet_map ρR₀
      (isSerreFibration_reindexAnchors φ hφ (isOpen_boxUnion R.box))
    have : Fibration (R.partAnchors x) := R.fibration_partAnchors x
    let PR := (SSet.Subcomplex.ofSimplex (singVertex qR)).preimage (TopCat.toSSet.map ρR₀)
    have hiR : IsEmbedding iR := isEmbedding_anchorsIncl R.boxUnion_subset
    have := mono_toSSet_map iR hiR.injective
    let M := upPart.{0} (factorPart R.arrow (point z))
    have hincl : R.partAnchors x ≫ TopCat.toSSet.map iR = M.ι ≫ η := R.partAnchors_incl x hP
    have hmem : ∀ c : Anchors (Fin (cubeCount z)) (boxUnion R.box),
        reindexAnchors φ hφ (boxUnion R.box) c = qR ↔
          reindexAnchors φ hφ V (anchorsIncl R.boxUnion_subset c) = q :=
      reindexAnchors_eq_iff φ hφ R.boxUnion_subset qR q rfl
    refine Canon.IsWeakEquivalence.of_range_eq (m := η)
      (j := (PR.preimage (R.partAnchors x)).ι ≫ M.ι) (i := PR.ι ≫ TopCat.toSSet.map iR)
      (j' := Subfunctor.ι _ ≫ K.ι) (i' := Subfunctor.ι _ ≫ TopCat.toSSet.map e) ?_ ?_ ?_ ?_
      (Canon.IsWeakEquivalence.fromPreimage_ofSimplex (f := TopCat.toSSet.map ρR₀)
        (g := R.partAnchors x ≫ TopCat.toSSet.map ρR₀) rfl
        (R.isWeakEquivalence_partAnchors x) (singVertex qR))
    · have key : ∀ {m : SimplexCategoryᵒᵖ} (s : (M : SSet.{0}).obj m),
          s ∈ (PR.preimage (R.partAnchors x)).obj m ↔ s.1 ∈ K.obj m := fun {m} s => by
        show (R.partAnchors x).app m s ∈ PR.obj m ↔ η.app m s.1 ∈ Pr.obj m
        rw [mem_preimage_singVertex, mem_preimage_singVertex,
          show η.app m s.1 = (TopCat.toSSet.map iR).app m ((R.partAnchors x).app m s) from
            (ConcreteCategory.congr_hom (NatTrans.congr_app hincl m) s).symm]
        exact forall_congr' fun t => hmem _
      refine Subfunctor.ext (funext fun m => Set.ext fun s => ⟨?_, ?_⟩)
      · rintro ⟨⟨⟨s, hsM⟩, hs⟩, rfl⟩
        exact ⟨⟨⟨s, (key ⟨s, hsM⟩).1 hs⟩, hsM⟩, rfl⟩
      · rintro ⟨⟨⟨s, hsK⟩, hsM⟩, rfl⟩
        exact ⟨⟨⟨s, hsM⟩, (key ⟨s, hsM⟩).2 hsK⟩, rfl⟩
    · refine Subfunctor.ext (funext fun m => Set.ext fun σ => ⟨?_, ?_⟩)
      · rintro ⟨⟨τ, hτ⟩, rfl⟩
        have hτ' := (mem_preimage_singVertex ρR₀ qR τ).1 hτ
        obtain ⟨υ, hυ⟩ := (mem_range_toSSet_map e he ((TopCat.toSSet.map iR).app m τ)).2
          fun t => ⟨⟨_, (hmem _).1 (hτ' t)⟩, rfl⟩
        refine ⟨⟨υ, fun t => ?_⟩, hυ⟩
        show (TopCat.toSSetObjEquiv _ m υ t).1 ∈ coveredAnchors R _
        rw [← range_anchorsIncl]
        exact ⟨TopCat.toSSetObjEquiv _ m τ t,
          (congrArg (fun v => TopCat.toSSetObjEquiv A m v t) hυ).symm⟩
      · rintro ⟨⟨υ, hυ⟩, rfl⟩
        obtain ⟨τ, hτ⟩ := (mem_range_toSSet_map iR hiR ((TopCat.toSSet.map e).app m υ)).2
          fun t => (range_anchorsIncl R _).ge (hυ t)
        refine ⟨⟨τ, (mem_preimage_singVertex ρR₀ qR τ).2 fun t => (hmem _).2 ?_⟩, hτ⟩
        exact (congrArg (reindexAnchors φ hφ V)
          (congrArg (fun v => TopCat.toSSetObjEquiv A m v t) hτ)).trans
          (TopCat.toSSetObjEquiv _ m υ t).2
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ TopCat.toSSet.map iR) (SSet.Subcomplex.fromPreimage_ι _ _)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hincl).trans (Category.assoc _ _ _).symm)))
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ TopCat.toSSet.map e)
        (SSet.Subcomplex.lift_ι _ _))).trans ?_
      rw [Category.assoc, hg, Category.assoc]

end FieldTheoryResults.DefectTriple
