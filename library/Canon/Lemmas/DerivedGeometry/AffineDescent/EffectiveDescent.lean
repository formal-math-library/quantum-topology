import Canon.Lemmas.DerivedGeometry.AffineDescent.ApexInitial
import Canon.Lemmas.DerivedGeometry.AffineDescent.ModelCone
import Canon.Lemmas.DerivedGeometry.AffineDescent.TupleSections
import Canon.Lemmas.DerivedGeometry.Sieves.BaseChange
import Canon.Lemmas.InfinityCat.LocallyContractibleFibres
import Canon.Lemmas.InfinityCat.MarkedDescent.LeftFibrationSections
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# Effective étale descent of affines

Let `T` be a left fibration over an affine `L` that is a derived stack, `x ⟶ b` an edge over an
étale covering and suppose that the base change of `T` to the slice under `b` is affine.  The
tuples over `b` give a diagram of copowers in `L`; its apex `z` has the sieve of `b` for covering,
so the diagram of initial tuples in `T` descends to a point `t` over `z`, and `t` is initial:
`T` is affine.

## Main results

* `DerivedGeometry.AffineDescent.descends_apex`: descent along the diagram under the apex.
* `DerivedGeometry.AffineDescent.exists_descended_point`: the descended point.
* `DerivedGeometry.AffineDescent.exists_isStronglyInitial_of_etale`: effective descent.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat CommDGAlgCat
open InfinityCat.LeftLocalization (Restricts slice sliceEnd identityArrow sliceEnd_identityArrow
  leftFibrations_sliceEnd sliceEdge sliceMap subι sieve)
open InfinityCat.MarkedPair (Descends)

noncomputable section

namespace InfinityCat

/-- The class of an arrow out of a point is the image of any class to it from the identity. -/
theorem LeftLocalization.edgeClass_sliceEdge {S : SSet.{u}} [Quasicategory S] {s : S _⦋0⦌}
    {v : (slice s) _⦋0⦌} (κ : hoObj (identityArrow s) ⟶ hoObj v) :
    edgeClass (sliceEdge v) =
      eqToHom (congrArg hoObj (sliceEnd_identityArrow s).symm) ≫ imageClass (sliceEnd s) κ := by
  have := quasicategory_slice s
  obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq κ
  obtain ⟨h₁⟩ := nonempty_compStruct_upper ε
  obtain ⟨h₂⟩ := nonempty_compStruct_lower ε
  have hu := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₁⟩
  have hl := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₂⟩
  have hi := edgeClass_comp_eqToHom (sliceEdge (identityArrow s)) (SSet.Edge.id s)
    (sliceEdge_identityArrow s) rfl (sliceEnd_identityArrow s)
  replace hl := ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.id_comp _)).symm.trans hl
  refine hl.trans (hu.symm.trans (congrArg (· ≫ imageClass (sliceEnd s) (edgeClass ε)) ?_))
  have key : ∀ {y : S _⦋0⦌} (f : hoObj s ⟶ hoObj y) (h : y = s),
      f ≫ eqToHom (congrArg hoObj h) = 𝟙 _ → f = eqToHom (congrArg hoObj h.symm) := by
    rintro y f rfl hf
    simpa using hf
  exact key _ (sliceEnd_identityArrow s) (hi.trans ((Category.id_comp _).trans (Truncated.HomotopyCategory.homMk_id _)))

/-- A component of a homotopy over the base has trivial image. -/
theorem imageClass_component_over {C D S : SSet.{u}} {q : D ⟶ S} {F G : C ⟶ D}
    (h : C ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G)
    (hq : h ≫ q = fst C Δ[1] ≫ F ≫ q) (k : C _⦋0⦌)
    (e : q.app _ (G.app _ k) = q.app _ (F.app _ k)) :
    imageClass q (edgeClass (MapEdge.component h h₀ h₁ k)) ≫ eqToHom (congrArg hoObj e) =
      𝟙 _ := by
  have he : ((MapEdge.component h h₀ h₁ k).map q).edge =
      (SSet.Edge.id (q.app _ (F.app _ k))).edge := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hq]
    exact component_fst_comp (F ≫ q) k
  exact (edgeClass_comp_eqToHom _ _ he rfl e).trans
    ((Category.id_comp _).trans (Truncated.HomotopyCategory.homMk_id _))

/-- Bijectivity of precomposition with a pair of maps moves along equalities of a source and the
target. -/
theorem bijective_comp_pair_of_eqToHom {D : Type*} [Category D] {A A' B P P' Z : D}
    (hA : A' = A) (hP : P = P') {i₁ : A ⟶ P} {i₂ : B ⟶ P} {j₁ : A' ⟶ P'} {j₂ : B ⟶ P'}
    (e₁ : j₁ = eqToHom hA ≫ i₁ ≫ eqToHom hP) (e₂ : j₂ = i₂ ≫ eqToHom hP)
    (h : Function.Bijective fun t : P ⟶ Z => (i₁ ≫ t, i₂ ≫ t)) :
    Function.Bijective fun t : P' ⟶ Z => (j₁ ≫ t, j₂ ≫ t) := by
  subst hA hP
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e₁ e₂
  subst e₁ e₂
  exact h

namespace relativeContravariantNerve

variable {I : Type u} [SmallCategory I] {P : Iᵒᵖ ⥤ SSet.{u}}

/-- A section of the projection takes values in the terms of the diagram. -/
theorem exists_app_eq_inclusion {φ : nerve I ⟶ relativeContravariantNerve P}
    (hφ : φ ≫ proj P = 𝟙 _) (i : I) :
    ∃ x, φ.app (op ⦋0⦌) (nerveEquiv.symm i) = (inclusion P i).app _ x := by
  have hc : (show ContravariantNerveSimplex P ⦋0⦌ from
      φ.app (op ⦋0⦌) (nerveEquiv.symm i)).chain = nerveEquiv.symm i :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋0⦌)) (nerveEquiv.symm i) :)
  revert hc
  generalize φ.app (op ⦋0⦌) (nerveEquiv.symm i) = s
  intro hc
  obtain rfl : (show ContravariantNerveSimplex P ⦋0⦌ from s).chain.obj 0 = i :=
    (congrArg (fun c => c.obj 0) hc).trans rfl
  let s' : ContravariantNerveSimplex P ⦋0⦌ := s
  refine ⟨s'.family ⦋0⦌ (𝟙 _), simplex_ext (s := s') (ComposableArrows.ext₀ rfl) fun n θ => ?_⟩
  refine Eq.trans ?_ (compat_id s' θ)
  have h : homOfLE (Fin.zero_le (θ.toOrderHom 0)) =
      eqToHom (Subsingleton.elim (α := Fin 1) 0 (θ.toOrderHom 0)) :=
    Subsingleton.elim _ _
  rw [h, eqToHom_map]
  rfl

end relativeContravariantNerve

end InfinityCat

namespace DerivedGeometry.AffineDescent

variable {k : Type u} [CommRing k] [Algebra ℚ k] {T L : SSet.{u + 1}} {p : T ⟶ L}
  {r : L ⟶ animatedAlgebras k}

/-- **The coproduct with an étale covering is one.** -/
theorem mem_etaleCoverings_of_coproduct (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hr : leftFibrations r) {x : L _⦋0⦌} (hx : IsStronglyInitial x) {b : L _⦋0⦌}
    (e : SSet.Edge x b) (he : r.app _ e.edge ∈ etaleCoverings k) {a v : L _⦋0⦌}
    (α : SSet.Edge a v) (i₂ : hoObj b ⟶ hoObj v)
    (huniv : ∀ z : L _⦋0⦌,
      Function.Bijective fun t : hoObj v ⟶ hoObj z => (edgeClass α ≫ t, i₂ ≫ t)) :
    r.app _ α.edge ∈ etaleCoverings k := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨R, ⟨ix⟩⟩ := exists_model hT (r.app _ x)
  obtain ⟨E, ib, hy, hflat, het, hff⟩ := exists_model_extension hT (e.map r) ix he.1 he.2
  obtain ⟨F, ia, iv, -, h₁, -⟩ :=
    exists_coproduct_models hT hr hx ix E ib (β := edgeClass e) hy (i₁ := edgeClass α) (i₂ := i₂)
      huniv
  obtain ⟨hflat', het', hff'⟩ := E.isFlatMap_and_etale_push
    (Z := CellExtension.semifreeTotal F) F.incl hflat het hff
  let φ : (CellExtension.semifreeTotal F).1 ⟶ (CellExtension.semifreePushout F E).1 :=
    (E.push F.incl).incl
  have h : edgeClass (α.map r) ≫ iv.hom = ia.hom ≫ modelledMap φ := h₁
  exact ⟨(isEtale_iff_of_modelledMap (α.map r) ia iv φ h).2 ⟨hflat', het'⟩,
    (isFaithfullyFlat_iff_of_modelledMap (α.map r) ia iv φ h).2 ⟨hff', hflat'.2⟩⟩

/-- **Descent along the sieve of an arrow over an étale covering**, over an affine base. -/
theorem restricts_sieve_end (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hp : leftFibrations p) (hr : leftFibrations r) {x : L _⦋0⦌} (hx : IsStronglyInitial x)
    (hTd : HasEtaleDescent (Over.mk (p ≫ r))) {z : L _⦋0⦌} (v : (slice z) _⦋0⦌)
    (hv : r.app _ (sliceEdge v).edge ∈ etaleCoverings k) :
    Restricts (subι (sliceEnd z) (sieve fun _ : Unit => v)) (Over.mk p) := by
  have := animatedAlgebras.quasicategory k
  have := hr.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration r
  let v₁ := (sliceMap r z).app _ v
  have hv₁ : (sliceEdge v₁).edge ∈ etaleCoverings k := by
    rw [← LeftLocalization.map_sliceEdge_edge r z v]
    exact hv
  have key : ∀ V : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations V.hom →
      HasEtaleDescent V → Restricts (subι (sliceEnd z ≫ r) (sieve fun _ : Unit => v)) V :=
    fun V hV hd => by
      have h := LeftLocalization.restricts_preimage_of_rlp (sliceEnd (r.app _ z)) (sliceMap r z)
        (LeftLocalization.rlp_sliceMap hr z) _ hV
        (HasEtaleDescent.restricts_sieve hT hV hd v₁ hv₁.1 hv₁.2)
      rw [LeftLocalization.sliceMap_sliceEnd,
        LeftLocalization.preimage_sieve hr (fun _ : Unit => v)] at h
      exact h
  have : Mono (subι (sliceEnd z ≫ r) (sieve fun _ : Unit => v)).left :=
    inferInstanceAs (Mono (Subcomplex.ι _))
  exact Restricts.lift (W := Over.mk (p ≫ r)) (M := Over.mk r)
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hp hr) hr (Over.homMk p rfl) hp
    (key (Over.mk (p ≫ r)) (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hp hr) hTd)
    (LeftLocalization.restricts_of_isStronglyInitial (W := (Prestack.Spec (r.app _ x)).1)
      (W' := Over.mk r) (Prestack.Spec (r.app _ x)).2 hr
      (HomInitial.isStronglyInitial_identity (r.app _ x)) hx (SSet.yonedaEquiv_const _).symm _
      (key _ (Prestack.Spec (r.app _ x)).2 (Prestack.hasEtaleDescent_spec hT _)))
    (Over.homMk (sliceEnd z) rfl)

omit [Algebra ℚ k] in
/-- The arrows out of `z` with an arrow from `b` to their ends form the sieve of the leg of a
coproduct of `z` and `b`. -/
theorem fullSubcomplex_imageVertices_eq_sieve [Quasicategory L] {b z : L _⦋0⦌}
    {v : (slice z) _⦋0⦌} (β : hoObj b ⟶ hoObj ((sliceEnd z).app _ v))
    (huniv : ∀ w : L _⦋0⦌, Function.Bijective
      fun t : hoObj ((sliceEnd z).app _ v) ⟶ hoObj w => (edgeClass (sliceEdge v) ≫ t, β ≫ t)) :
    InfinityCat.fullSubcomplex (slice z) (imageVertices (coverMap (sliceEnd z) b)) =
      sieve fun _ : Unit => v := by
  refine congrArg (InfinityCat.fullSubcomplex (slice z)) (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨c, rfl⟩
    obtain ⟨j⟩ := (HomInitial.isStronglyInitial_identity b).nonempty_edge
      ((pullback.fst _ (sliceEnd z)).app _ c)
    have hc : (altSlice.forget (SSet.const b : Δ[0] ⟶ L)).app _
        ((pullback.fst _ (sliceEnd z)).app _ c) =
          (sliceEnd z).app _ ((coverMap (sliceEnd z) b).app _ c) :=
      congrArg (fun φ : cover (sliceEnd z) b ⟶ L => φ.app _ c) pullback.condition
    obtain ⟨t, ht⟩ := (huniv _).2 (edgeClass (sliceEdge ((coverMap (sliceEnd z) b).app _ c)),
      eqToHom (congrArg hoObj (SSet.yonedaEquiv_const b).symm) ≫
        imageClass (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) (edgeClass j) ≫
          eqToHom (congrArg hoObj hc))
    exact ⟨(), (LeftLocalization.nonempty_edge_slice_iff v _).2 ⟨t, congrArg Prod.fst ht⟩⟩
  · rintro ⟨i, ⟨ε⟩⟩
    obtain ⟨f, -⟩ := TwoCells.exists_homMk_eq (β ≫ edgeClass (ε.map (sliceEnd z)))
    obtain ⟨c, -, hc⟩ := exists_pullback_app
      (r₁ := altSlice.forget (SSet.const b : Δ[0] ⟶ L)) (r₂ := sliceEnd z)
      (altSlice.edgeVertex b f) y (SSet.yonedaEquiv_const _)
    exact ⟨c, hc⟩

omit [Algebra ℚ k] in
/-- Descent along a map gives locality along it. -/
theorem isLocalAlong_of_descends (hp : leftFibrations p) {K K' : SSet.{u + 1}} (g : K' ⟶ K)
    (v : K ⟶ L) (h : Descends p v g) :
    IsLocalAlong (Over.homMk g rfl : Over.mk (g ≫ v) ⟶ Over.mk v) (Over.mk p) := by
  have := hp.kanComplex_mapOver v
  have := hp.kanComplex_mapOver (g ≫ v)
  rw [isLocalAlong_iff_isEquivalence_precomp]
  change InfinityCat.IsEquivalence (mapOver.precomp g (rfl : g ≫ v = g ≫ v) p)
  exact (isEquivalence_iff_isWeakEquivalence _).2
    ((MarkedPair.descends_iff_isWeakEquivalence_precomp hp g).1 h)

/-- **Descent along a diagram of copowers under its apex.** -/
theorem descends_apex [Quasicategory L] (hT : InfinityCat.IsEquivalence (toAnimated k)) (hp : leftFibrations p)
    (hr : leftFibrations r) {x : L _⦋0⦌} (hx : IsStronglyInitial x)
    (hTd : HasEtaleDescent (Over.mk (p ≫ r))) {b : L _⦋0⦌} (e : SSet.Edge x b)
    (he : r.app _ e.edge ∈ etaleCoverings k)
    {ψ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ relativeContravariantNerve (sliceTuples b)}
    (hψ : ψ ≫ relativeContravariantNerve.proj _ = 𝟙 _)
    (hcop : ∀ (n : ℕ) w, Function.Bijective
      fun t : (diagramHo (ψ ≫ sliceTuplesDesc b)).obj (AsSmall.up.obj ⦋n + 1⦌) ⟶ w =>
        ((diagramHo (ψ ≫ sliceTuplesDesc b)).map
            (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))) ≫ t,
          tupleBase ψ ≫ (diagramHo (ψ ≫ sliceTuplesDesc b)).map
            (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫ t))
    {z : L _⦋0⦌} {D : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ slice z}
    (hD : D ≫ sliceEnd z = ψ ≫ sliceTuplesDesc b)
    (κ : hoObj (identityArrow z) ⟶
      hoObj (D.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌))))
    (huniv : ∀ w, Function.Bijective
      fun t : (diagramHo (ψ ≫ sliceTuplesDesc b)).obj (AsSmall.up.obj ⦋0⦌) ⟶ w =>
        ((imageClass (sliceEnd z) κ ≫
            eqToHom (congrArg (fun φ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L =>
              hoObj (φ.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)))) hD)) ≫ t,
          tupleBase ψ ≫ t)) :
    Descends p (sliceEnd z) D := by
  have := animatedAlgebras.quasicategory k
  have hπ : leftFibrations (sliceEnd z) := leftFibrations_sliceEnd z
  have := LeftLocalization.quasicategory_slice z
  let v := D.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌))
  have hv := congrArg (fun φ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L =>
    φ.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌))) hD
  let β : hoObj b ⟶ hoObj ((sliceEnd z).app _ v) :=
    tupleBase ψ ≫ eqToHom (congrArg hoObj hv.symm)
  have huniv' : ∀ w : L _⦋0⦌, Function.Bijective
      fun t : hoObj ((sliceEnd z).app _ v) ⟶ hoObj w => (edgeClass (sliceEdge v) ≫ t, β ≫ t) :=
    fun w => bijective_comp_pair_of_eqToHom (congrArg hoObj (sliceEnd_identityArrow z).symm)
      (congrArg hoObj hv.symm)
      ((LeftLocalization.edgeClass_sliceEdge κ).trans (congrArg (_ ≫ ·)
        ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _).symm).trans
          (Category.assoc _ _ _).symm))))
      rfl (huniv (hoObj w))
  have hR := restricts_sieve_end hT hp hr hx hTd v
    (mem_etaleCoverings_of_coproduct hT hr hx e he (sliceEdge v) β huniv')
  rw [← fullSubcomplex_imageVertices_eq_sieve β huniv'] at hR
  have himage : Descends p (sliceEnd z)
      (InfinityCat.fullSubcomplex (slice z) (imageVertices (coverMap (sliceEnd z) b))).ι :=
    (MarkedPair.descends_iff_isWeakEquivalence_precomp hp _).2
      (CobordismLow.isWeakEquivalence_of_rlp fun i _ =>
        hR i (MorphismProperty.monomorphisms.infer_property i))
  obtain ⟨φ, hφ, rfl, hφψ⟩ := exists_section_of_lift hψ hD
  choose y hy using relativeContravariantNerve.exists_app_eq_inclusion hφ
  have hinit : ∀ i, IsStronglyInitial (y i) := isStronglyInitial_tuples
    (isAffineMorphism_forget hT hr hx b) hπ (LeftLocalization.isStronglyInitial_identityArrow z) hφ
    hy hφψ κ hv huniv hcop
  let η₀ : (Functor.const (AsSmall.{u + 1} SimplexCategory)).obj (AsSmall.up.obj ⦋0⦌) ⟶
      AsSmall.down ⋙ shiftSimplex ⋙ AsSmall.up :=
    { app := fun i => AsSmall.up.map (shiftSimplexZero.app (AsSmall.down.obj i))
      naturality := fun i j α =>
        (Category.id_comp _).trans ((congrArg AsSmall.up.map
          ((shiftSimplexZero.naturality (AsSmall.down.map α)).symm.trans
            (Category.id_comp _))).symm.trans (AsSmall.up.map_comp _ _)) }
  exact (descends_image_iff_of_tupleSection
    (e := (AsSmall.down : AsSmall.{u + 1} SimplexCategory ⥤ SimplexCategory))
    (D := AsSmall.down ⋙ shiftSimplex ⋙ AsSmall.up)
    (η := Functor.whiskerRight (Functor.whiskerLeft AsSmall.down shiftSimplexSucc) AsSmall.up)
    (η₀ := η₀) (τ := 𝟙 _)
    (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _
      (altSlice.leftFibrations_forget _))
    rfl (fun i => Category.comp_id _) (fun i a => rfl) hφ hinit hy
    hp.isCoCartesianFibration (sliceEnd z)).1 himage

/-- **The descended point.**  A lift of a diagram of copowers to a derived stack descends to a
point over the apex with an arrow to its value at `⦋0⦌`. -/
theorem exists_descended_point [Quasicategory L] (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hp : leftFibrations p) (hr : leftFibrations r) {x : L _⦋0⦌} (hx : IsStronglyInitial x)
    (hTd : HasEtaleDescent (Over.mk (p ≫ r))) {b : L _⦋0⦌} (e : SSet.Edge x b)
    (he : r.app _ e.edge ∈ etaleCoverings k) {d : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ T}
    {ψ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ relativeContravariantNerve (sliceTuples b)}
    (hψ : ψ ≫ relativeContravariantNerve.proj _ = 𝟙 _) (hd : d ≫ p = ψ ≫ sliceTuplesDesc b)
    (hcop : ∀ (n : ℕ) w, Function.Bijective
      fun t : (diagramHo (ψ ≫ sliceTuplesDesc b)).obj (AsSmall.up.obj ⦋n + 1⦌) ⟶ w =>
        ((diagramHo (ψ ≫ sliceTuplesDesc b)).map
            (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))) ≫ t,
          tupleBase ψ ≫ (diagramHo (ψ ≫ sliceTuplesDesc b)).map
            (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫ t)) :
    ∃ (t : T _⦋0⦌) (a : hoObj t ⟶
        hoObj (d.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)))),
      ∀ w, Function.Bijective
        fun s : (diagramHo (ψ ≫ sliceTuplesDesc b)).obj (AsSmall.up.obj ⦋0⦌) ⟶ w =>
          ((imageClass p a ≫
              eqToHom (congrArg (fun φ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L =>
                hoObj (φ.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)))) hd)) ≫ s,
            tupleBase ψ ≫ s) := by
  have := animatedAlgebras.quasicategory k
  have := hp.innerFibration
  have : Quasicategory T := quasicategory_of_innerFibration p
  obtain ⟨z, D, hD, κ, huniv⟩ := exists_apex hT hr hx e he _ (tupleBase ψ) hcop
  have : Quasicategory (Over.mk (sliceEnd z)).left := LeftLocalization.quasicategory_slice z
  obtain ⟨σ, hσ⟩ := (isLocalAlong_of_descends hp D (sliceEnd z)
    (descends_apex hT hp hr hx hTd e he hψ hcop hD κ huniv)).exists_comp_areNaturallyEquivalentOver
      (T := Over.mk (D ≫ sliceEnd z)) (Q := Over.mk p) hp (Over.homMk d (hd.trans hD.symm))
  obtain ⟨K, k₀, k₁, hK, -⟩ := hσ.exists_invertibleTransformation
  let o : (nerve (AsSmall.{u + 1} SimplexCategory) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)
  let c : hoObj (σ.left.app _ (D.app (op ⦋0⦌) o)) ⟶ hoObj (d.app (op ⦋0⦌) o) :=
    edgeClass (MapEdge.component K k₀ k₁ o)
  refine ⟨σ.left.app _ (identityArrow z), imageClass σ.left κ ≫ c, fun w => ?_⟩
  have hσp : σ.left ≫ p = sliceEnd z := Over.w σ
  have e₁ : p.app _ (σ.left.app _ (D.app (op ⦋0⦌) o)) = (sliceEnd z).app _ (D.app (op ⦋0⦌) o) :=
    congrArg (fun φ : slice z ⟶ L => φ.app _ (D.app (op ⦋0⦌) o)) hσp
  have e₂ : p.app _ (d.app (op ⦋0⦌) o) = p.app _ (σ.left.app _ (D.app (op ⦋0⦌) o)) :=
    ((congrArg (fun φ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L => φ.app (op ⦋0⦌) o)
      (hd.trans hD.symm)).trans e₁.symm :)
  have hc : imageClass p c ≫ eqToHom (congrArg hoObj e₂) = 𝟙 _ :=
    imageClass_component_over K k₀ k₁ hK o e₂
  let e₃ : hoObj ((sliceEnd z).app _ (D.app (op ⦋0⦌) o)) =
      (diagramHo (ψ ≫ sliceTuplesDesc b)).obj (AsSmall.up.obj ⦋0⦌) :=
    congrArg (fun φ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L => hoObj (φ.app (op ⦋0⦌) o)) hD
  let e₄ : hoObj (p.app _ (d.app (op ⦋0⦌) o)) =
      (diagramHo (ψ ≫ sliceTuplesDesc b)).obj (AsSmall.up.obj ⦋0⦌) :=
    congrArg (fun φ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L => hoObj (φ.app (op ⦋0⦌) o)) hd
  have hA : hoObj (p.app _ (σ.left.app _ (identityArrow z))) =
      hoObj ((sliceEnd z).app _ (identityArrow z)) :=
    congrArg (fun φ : slice z ⟶ L => hoObj (φ.app _ (identityArrow z))) hσp
  have hm : imageClass p c ≫ eqToHom e₄ = eqToHom ((congrArg hoObj e₁).trans e₃) :=
    ((congrArg (imageClass p c ≫ ·) (eqToHom_trans (congrArg hoObj e₂)
      ((congrArg hoObj e₁).trans e₃)).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans (Category.id_comp _))))
  have key : imageClass p (imageClass σ.left κ ≫ c) ≫ eqToHom e₄ =
      eqToHom hA ≫ (imageClass (sliceEnd z) κ ≫ eqToHom e₃) :=
    ((congrArg (· ≫ _) (imageClass_comp p _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg₂ (· ≫ ·) (imageClass_imageClass σ.left p κ) hm).trans
        ((congrArg (_ ≫ ·) (eqToHom_trans (congrArg hoObj e₁) e₃).symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (imageClass_congr hσp κ)).trans
            (Category.assoc _ _ _)))))))
  exact bijective_comp_pair_of_eqToHom hA rfl
    (key.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)) (Category.comp_id _).symm (huniv w)

/-- **Effective étale descent of affines.** -/
theorem exists_isStronglyInitial_of_etale (hT : InfinityCat.IsEquivalence (toAnimated k))
    {T L : SSet.{u + 1}} (p : T ⟶ L) (r : L ⟶ animatedAlgebras k) (hp : leftFibrations p)
    (hr : leftFibrations r) (hTs : IsDerivedStack (Over.mk (p ≫ r))) (l₀ b : L _⦋0⦌)
    (e : SSet.Edge l₀ b) (hl₀ : IsStronglyInitial l₀) (he : r.app _ e.edge ∈ etaleCoverings k)
    (hu : ∃ u : (pullback (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial u) :
    ∃ t : T _⦋0⦌, IsStronglyInitial t := by
  have := animatedAlgebras.quasicategory k
  have := hr.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration r
  obtain ⟨u, hu⟩ := hu
  have hb := isAffineMorphism_forget hT hr hl₀ b
  obtain ⟨d, ψ, hψ, hd, hd₀, hv, hcop⟩ := exists_copowerSection hb hp hu
  obtain ⟨t, a, huniv⟩ := exists_descended_point hT hp hr hl₀ hTs.2.2 e he hψ hd hcop
  obtain ⟨j⟩ := (HomInitial.isStronglyInitial_identity b).nonempty_edge
    ((pullback.fst (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p).app _ u)
  have H : p.app _ ((coverMap p b).app _ u) = (altSlice.forget (SSet.const b : Δ[0] ⟶ L)).app _
      ((pullback.fst _ p).app _ u) := snd_app_pullback u
  have hD := (congrArg (fun φ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L =>
    φ.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌))) hd :)
  have hP := H.symm.trans ((congrArg (p.app _) hd₀.symm).trans hD)
  refine ⟨t, isStronglyInitial_of_coproduct hT hp hr hTs.2.2 hl₀ e he hb hu
    (a ≫ eqToHom (congrArg hoObj hd₀)) (edgeClass j) H fun w => ?_⟩
  refine (bijective_comp_iff_of_eqToHom (v₁ := tupleBase ψ) (congrArg hoObj hP)
    (congrArg hoObj (SSet.yonedaEquiv_const b)) rfl ?_ ?_).2 (huniv w)
  · rw [tupleBase_eq hv (edgeClass j) hP]
    exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm
  · have key : ∀ {c c' : T _⦋0⦌} (a : hoObj t ⟶ hoObj c) (h : c = c') {q q' : L _⦋0⦌}
        (H : p.app _ c' = q) (H' : q = q'),
        (imageClass p (a ≫ eqToHom (congrArg hoObj h)) ≫ eqToHom (congrArg hoObj H)) ≫
          eqToHom (congrArg hoObj H') =
        imageClass p a ≫ eqToHom (congrArg hoObj (((congrArg (p.app _) h).trans H).trans H')) := by
      intro c c' a h q q' H H'
      subst h H H'
      simp only [eqToHom_refl, Category.comp_id]
    exact (key a hd₀ H hP).trans (Category.id_comp _).symm

end DerivedGeometry.AffineDescent

end
