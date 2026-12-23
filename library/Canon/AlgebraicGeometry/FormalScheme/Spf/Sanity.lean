import Canon.AlgebraicGeometry.Adic.AdicSpace.Affinoid
import Canon.AlgebraicGeometry.FormalScheme.Spf
import Canon.Lemmas.AdicSpace.StalkGerm
import Canon.Lemmas.ComplementaryLemmas.Spf.DiscreteSections
import Canon.Lemmas.ComplementaryLemmas.Spf.RigidPoints
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.Topology.Sheaves.PUnit
import Mathlib.Algebra.Group.Pi.Units

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

namespace FormalSpectrum

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- Every point of `Spf A` contains an ideal of definition: `Spf A ⊆ V(I)`. -/
theorem le_asIdeal {I : Ideal A} (hI : IsAdic I) (x : FormalSpectrum A) : I ≤ x.1.asIdeal := by
  intro a ha
  have hb : (𝓝 (0 : A)).HasBasis (fun _ : ℕ => True) fun n => ((I ^ n : Ideal A) : Set A) :=
    hI ▸ Ideal.hasBasis_nhds_zero_adic I
  obtain ⟨n, -, hn⟩ := hb.mem_iff.1 (x.2.mem_nhds x.1.asIdeal.zero_mem)
  exact x.1.isPrime.mem_of_pow_mem n (hn (Ideal.pow_mem_pow ha n))

/-- For a discrete ring every prime is open: `Spf A = Spec A` as sets. -/
theorem exists_eq_of_discrete [DiscreteTopology A] (x : PrimeSpectrum A) :
    ∃ y : FormalSpectrum A, y.1 = x :=
  ⟨⟨x, isOpen_discrete _⟩, rfl⟩

/-- `D(f)` is empty for `f` in an ideal of definition. -/
theorem basicOpen_eq_bot {I : Ideal A} (hI : IsAdic I) {f : A} (hf : f ∈ I) : basicOpen f = ⊥ :=
  eq_bot_iff.2 fun x hx => absurd (le_asIdeal hI x hf) hx

/-- `D(1)` is the whole of `Spf A`. -/
theorem basicOpen_one : basicOpen (1 : A) = ⊤ :=
  eq_top_iff.2 fun x _ => show (1 : A) ∉ x.1.asIdeal from
    fun h => x.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

omit [TopologicalSpace A] in
/-- `f` becomes a unit in `𝒪(D(f)) = A[1/f]^`. -/
theorem isUnit_toCompletedAway (I : Ideal A) (f : A) : IsUnit (toCompletedAway I f f) := by
  let := adicAway I f
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).map
    (UniformSpace.Completion.coeRingHom (α := Localization.Away f))

omit [TopologicalSpace A] in
/-- For the ideal `I = A` (indiscrete topology, `Spf A = ∅`) the completion `A[1/f]^` is the zero
ring. -/
theorem subsingleton_completedAway_top (f : A) :
    Subsingleton (completedAway (⊤ : Ideal A) f) := by
  let := adicAway (⊤ : Ideal A) f
  change Subsingleton (UniformSpace.Completion (Localization.Away f))
  have hi : (WithIdeal.i : Ideal (Localization.Away f)) = ⊤ := by
    change (⊤ : Ideal A).map (algebraMap A (Localization.Away f)) = ⊤
    exact Ideal.map_top _
  have hnhds : ∀ y : Localization.Away f, 𝓝 y = ⊤ := fun y =>
    top_unique ((Ideal.hasBasis_nhds_adic _ y).ge_iff.2 fun n _ => by
      simp only [hi, Ideal.top_pow, Submodule.top_coe, Set.image_univ, Filter.mem_top]
      exact Set.eq_univ_of_forall fun z => ⟨-y + z, add_neg_cancel_left y z⟩)
  have hcoe : ∀ y z : Localization.Away f,
      (y : UniformSpace.Completion (Localization.Away f)) = z := fun y z =>
    (Inseparable.map ((hnhds y).trans (hnhds z).symm : Inseparable y z)
      (UniformSpace.Completion.continuous_coe _)).eq
  exact ⟨fun a b => UniformSpace.Completion.induction_on₂ a b
    (isClosed_eq continuous_fst continuous_snd) hcoe⟩

/-- In any realisation of `Spf A`, the image of `f` in `𝒪(D(f))` is a unit. -/
theorem StructureSheaf.isUnit_map_toΓ {I : Ideal A} {hI : IsAdic I} (S : StructureSheaf A I hI)
    (f : A) :
    IsUnit ((S.sheaf.presheaf.map (homOfLE le_top : basicOpen f ⟶ ⊤).op).1 (S.toΓ f)) := by
  have h : (S.basicOpenIso f).hom.1
      ((S.sheaf.presheaf.map (homOfLE le_top : basicOpen f ⟶ ⊤).op).1 (S.toΓ f)) =
      toCompletedAway I f f := RingHom.congr_fun (S.basicOpenIso_toΓ f) f
  have hu := isUnit_toCompletedAway I f
  rw [← h] at hu
  convert hu.map (S.basicOpenIso f).inv.1 using 1
  exact (congrArg (fun φ => φ.1 ((S.sheaf.presheaf.map
    (homOfLE le_top : basicOpen f ⟶ ⊤).op).1 (S.toΓ f))) (S.basicOpenIso f).hom_inv_id).symm

end FormalSpectrum

/-- Characterisation: for a finitely generated ideal of definition of `A`, the space `Spf A` is a
formal scheme (with the single chart `U = ⊤`), whichever realisation of its structure sheaf. -/
theorem FormalScheme.exists_toSheafedSpace_eq {A : Type u} [CommRing A] [TopologicalSpace A]
    {I : Ideal A} (hI : IsAdic I) (hfg : I.FG) (S : FormalSpectrum.StructureSheaf A I hI) :
    ∃ X : FormalScheme.{u}, X.toSheafedSpace = S.toSheafedSpace :=
  ⟨⟨S.toSheafedSpace, fun _ => ⟨⟨⊤, A, I, hI, hfg, S, SheafedSpace.restrictTopIso _⟩, trivial⟩⟩,
    rfl⟩

/-- Degenerate case: a topologically ringed space with empty underlying space is a formal
scheme. -/
theorem FormalScheme.exists_of_isEmpty (X : SheafedSpace.{u + 1, u, u} TopCommRingCat.{u})
    [IsEmpty X.carrier] : ∃ Y : FormalScheme.{u}, Y.toSheafedSpace = X :=
  ⟨⟨X, fun x => isEmptyElim x⟩, rfl⟩

/-- Non-example: a topologically ringed space on a space that is not `T₀` (two points that no open
set separates) is not a formal scheme, whatever its sheaf: a chart `X|_U ≅ Spf A` is a
homeomorphism onto the `T₀` space `Spf A`. -/
theorem FormalScheme.not_exists_of_not_t0 (X : SheafedSpace.{u + 1, u, u} TopCommRingCat.{u})
    {x y : X.carrier} (hxy : x ≠ y) (h : ∀ U : Opens X.carrier, x ∈ U ↔ y ∈ U) :
    ¬ ∃ Y : FormalScheme.{u}, Y.toSheafedSpace = X := by
  rintro ⟨Y, rfl⟩
  obtain ⟨c, hc⟩ := Y.exists_affineChart x
  let e := TopCat.homeoOfIso ((SheafedSpace.forget _).mapIso c.iso)
  have : T0Space ((SheafedSpace.forget _).obj c.S.toSheafedSpace) :=
    inferInstanceAs (T0Space (FormalSpectrum c.A))
  have : T0Space c.U := e.isEmbedding.t0Space
  have hx : (⟨x, hc⟩ : c.U) = ⟨y, (h c.U).1 hc⟩ := by
    refine Inseparable.eq (inseparable_iff_forall_isOpen.2 fun s hs => ?_)
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hs
    exact h ⟨t, ht⟩
  exact hxy (congrArg Subtype.val hx)

/-- Degenerate case: a scheme with empty underlying space goes to a formal scheme with empty
underlying space (the empty scheme to the empty formal scheme). -/
theorem Scheme.FormalSchemeEmbedding.isEmpty_obj (E : Scheme.FormalSchemeEmbedding.{u})
    (X : Scheme.{u}) [IsEmpty X] : IsEmpty (E.functor.obj X).carrier :=
  ⟨fun x => isEmptyElim (show X from (E.forgetIso.hom.app X).base x)⟩

/-- Characterisation (`Spec R ↦ Spf R`, `R` discrete), on spaces: for `R` discrete, the space of
`E(Spec R)` is homeomorphic to the space `Spf R` of every realisation `S` of its structure sheaf. -/
theorem Scheme.FormalSchemeEmbedding.nonempty_homeomorph_spf (E : Scheme.FormalSchemeEmbedding.{u})
    (R : Type u) [CommRing R] [TopologicalSpace R] [DiscreteTopology R] {hI : IsAdic (⊥ : Ideal R)}
    (S : FormalSpectrum.StructureSheaf R ⊥ hI) :
    Nonempty ((E.functor.obj (Spec (CommRingCat.of R))).carrier ≃ₜ S.toSheafedSpace.carrier) :=
  ⟨(TopCat.homeoOfIso ((PresheafedSpace.forget _).mapIso
      (E.forgetIso.app (Spec (CommRingCat.of R))))).trans
    { toFun := fun x => ⟨x, isOpen_discrete _⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }⟩

/-- Characterisation (`Spec R ↦ Spf R`, `R` discrete), on global sections: for `R` discrete, the
global sections of `E(Spec R)` are `R` as a topological ring (the discrete topology). -/
theorem Scheme.FormalSchemeEmbedding.nonempty_iso_top (E : Scheme.FormalSchemeEmbedding.{u})
    (R : Type u) [CommRing R] [TopologicalSpace R] [DiscreteTopology R] :
    Nonempty ((E.functor.obj (Spec (CommRingCat.of R))).presheaf.obj (op ⊤) ≅
      TopCommRingCat.of R) := by
  let X := Spec (CommRingCat.of R)
  have : DiscreteTopology ((E.functor.obj X).presheaf.obj (op ⊤)) :=
    E.discreteTopology X ⊤ (isAffineOpen_top X)
  have := PresheafedSpace.c_isIso_of_iso (E.forgetIso.hom.app X)
  let e₁ := asIso ((E.forgetIso.hom.app X).c.app (op ⊤))
  let e : (E.functor.obj X).presheaf.obj (op ⊤) ≃+* R :=
    (e₁.symm ≪≫ Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  exact ⟨{ hom := ⟨e.toRingHom, continuous_of_discreteTopology⟩
           inv := ⟨e.symm.toRingHom, continuous_of_discreteTopology⟩
           hom_inv_id := Subtype.ext (RingHom.ext e.symm_apply_apply)
           inv_hom_id := Subtype.ext (RingHom.ext e.apply_symm_apply) }⟩

/-- Degenerate case: `X ↦ X^ad` sends a locally noetherian formal scheme with empty underlying
space to a space with empty underlying space. -/
theorem FormalScheme.AdicSpaceFunctor.isEmpty_obj (F : FormalScheme.AdicSpaceFunctor.{u})
    (X : ObjectProperty.FullSubcategory FormalScheme.IsLocallyNoetherian.{u})
    [IsEmpty X.obj.carrier] : IsEmpty (F.functor.obj X).carrier :=
  ⟨fun y => isEmptyElim ((F.toFormal X).base y)⟩

/-- Along `f : X → Y`, the image of `X^ad → Y^ad → Y` lies in the image of `f` (the map
`X^ad → X` is natural). -/
theorem FormalScheme.AdicSpaceFunctor.range_subset (F : FormalScheme.AdicSpaceFunctor.{u})
    {X Y : ObjectProperty.FullSubcategory FormalScheme.IsLocallyNoetherian.{u}} (f : X ⟶ Y) :
    Set.range ((F.functor.map f).hom ≫ F.toFormal Y).base ⊆ Set.range f.hom.hom.base := by
  rintro _ ⟨y, rfl⟩
  exact ⟨(F.toFormal X).base y, by rw [F.toFormal_natural f]; rfl⟩

/-- `ℤ_p` carries the `p`-adic topology. -/
theorem isAdic_span_p (p : ℕ) [Fact p.Prime] : IsAdic (Ideal.span {(p : ℤ_[p])}) := by
  have key : ∀ n : ℕ, ((Ideal.span {(p : ℤ_[p])} ^ n : Ideal ℤ_[p]) : Set ℤ_[p]) =
      Metric.closedBall 0 ((p : ℝ) ^ (-(n : ℤ))) := fun n => by
    ext x
    rw [Ideal.span_singleton_pow, SetLike.mem_coe, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      mem_closedBall_zero_iff]
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [key]
    exact IsUltrametricDist.isOpen_closedBall _
      (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne'
  · obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 hs
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    exact ⟨k, by rw [key]; exact (Metric.closedBall_subset_ball hk).trans hs⟩

open MvPowerSeries.WithPiTopology in
/-- `ℤ_p` with its `p`-adic topology is formally of finite type (`n = m = 0`). -/
theorem Algebra.isFormallyOfFiniteType_padicInt (p : ℕ) [Fact p.Prime] :
    Algebra.IsFormallyOfFiniteType p ℤ_[p] := by
  refine ⟨0, 0, ⊤, (MvPowerSeries.constantCoeff.comp MvPowerSeries.constantCoeff).comp
    (⊤ : Subring (MvPowerSeries (Fin 0) (MvPowerSeries (Fin 0) ℤ_[p]))).subtype, Fin.elim0,
    ?_, ?_, ?_, fun i => i.elim0, ?_⟩
  · refine Set.ext fun f => iff_of_true (Subring.mem_top f) ?_
    change MvPowerSeries.CoeffsTendstoZero f
    unfold MvPowerSeries.CoeffsTendstoZero
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot
  · exact fun a => ⟨⟨MvPowerSeries.C (MvPowerSeries.C a), trivial⟩, by
      simp only [RingHom.coe_comp, Subring.coe_subtype, Function.comp_apply,
        MvPowerSeries.constantCoeff_C]⟩
  · intro a h
    simp only [RingHom.coe_comp, Subring.coe_subtype, Function.comp_apply,
      MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply]
  · simpa only [Algebra.algebraMap_self, map_natCast, Matrix.range_empty, insert_empty_eq] using
      isAdic_span_p p

/-- `ℤ_p` with the discrete topology is not formally of finite type (`p` is not topologically
nilpotent). -/
theorem Algebra.not_isFormallyOfFiniteType_discrete (p : ℕ) [Fact p.Prime] :
    ¬ @Algebra.IsFormallyOfFiniteType p _ ℤ_[p] _ ⊥ _ := by
  rintro ⟨n, m, R, φ, x, -, -, -, -, h⟩
  set J := Ideal.span (insert (algebraMap ℤ_[p] ℤ_[p] p) (Set.range x))
  have h0 : ({0} : Set ℤ_[p]) ∈ @nhds ℤ_[p] J.adicTopology 0 := by
    rw [← (h : (⊥ : TopologicalSpace ℤ_[p]) = J.adicTopology)]
    let : TopologicalSpace ℤ_[p] := ⊥
    have : DiscreteTopology ℤ_[p] := ⟨rfl⟩
    exact mem_nhds_discrete.2 rfl
  obtain ⟨k, -, hk⟩ := (Ideal.hasBasis_nhds_zero_adic J).mem_iff.1 h0
  have hp : (p : ℤ_[p]) ^ k ∈ J ^ k := Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) k
  exact pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (hk hp)

end AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SpfSanity

open ComplementaryLemmas ComplementaryLemmas.RigidPoints

attribute [local instance] Classical.propDecidable

/-- The zero ring `PUnit` as a topological ring. -/
def zeroTopRing : TopCommRingCat.{0} := TopCommRingCat.of PUnit

/-- The ring hom into a zero ring. -/
def ringHomToSubsingleton (R S : Type) [CommRing R] [CommRing S] [Subsingleton S] : R →+* S where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _

/-- The morphism of topological rings into a zero ring. -/
def homToSubsingleton (R S : TopCommRingCat.{0}) [Subsingleton S] : R ⟶ S :=
  ⟨ringHomToSubsingleton R S, continuous_of_const fun _ _ => Subsingleton.elim _ _⟩

/-- Morphisms into a zero ring agree. -/
theorem hom_ext_subsingleton {R S : TopCommRingCat.{0}} [Subsingleton S] (f g : R ⟶ S) : f = g :=
  Subtype.ext (RingHom.ext fun _ => Subsingleton.elim _ _)

instance : Subsingleton zeroTopRing := inferInstanceAs (Subsingleton PUnit)

/-- The zero ring is terminal among topological rings. -/
def isTerminalZeroTopRing : IsTerminal zeroTopRing :=
  IsTerminal.ofUniqueHom (fun R => homToSubsingleton R zeroTopRing)
    fun _ _ => hom_ext_subsingleton _ _

instance : HasTerminal TopCommRingCat.{0} := isTerminalZeroTopRing.hasTerminal

instance : Subsingleton (⊤_ TopCommRingCat.{0}) := by
  let φ := (isTerminalZeroTopRing.uniqueUpToIso terminalIsTerminal).hom
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_zero φ.1, ← map_one φ.1]
  rfl

/-- Two zero rings are isomorphic topological rings. -/
def isoOfSubsingleton (R S : TopCommRingCat.{0}) [Subsingleton R] [Subsingleton S] : R ≅ S where
  hom := homToSubsingleton R S
  inv := homToSubsingleton S R
  hom_inv_id := hom_ext_subsingleton _ _
  inv_hom_id := hom_ext_subsingleton _ _

variable (p : ℕ) [Fact p.Prime]

/-- The ideal of definition `(p)` of `ℤ_p`. -/
abbrev idealP : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])}

/-- The maximal ideal `(p)` of `ℤ_p` is open. -/
theorem isOpen_maximalIdeal :
    IsOpen ((IsLocalRing.maximalIdeal ℤ_[p] : Ideal ℤ_[p]) : Set ℤ_[p]) := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  simpa only [pow_one] using (isAdic_iff.1 (isAdic_span_p p)).1 1

/-- The closed point `(p)` of `Spf ℤ_p`. -/
def closedPt : FormalSpectrum ℤ_[p] :=
  ⟨⟨IsLocalRing.maximalIdeal ℤ_[p], (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).isPrime⟩,
    isOpen_maximalIdeal p⟩

/-- `Spf ℤ_p` is the single point `(p)`. -/
theorem eq_closedPt (x : FormalSpectrum ℤ_[p]) : x = closedPt p := by
  have h := FormalSpectrum.le_asIdeal (isAdic_span_p p) x
  rw [← PadicInt.maximalIdeal_eq_span_p] at h
  exact Subtype.ext (PrimeSpectrum.ext
    ((IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).eq_of_le x.1.isPrime.ne_top h).symm)

/-- The point lies in `D(f)` iff `f` is a unit. -/
theorem mem_basicOpen_iff (f : ℤ_[p]) : closedPt p ∈ FormalSpectrum.basicOpen f ↔ IsUnit f :=
  IsLocalRing.notMem_maximalIdeal

/-- The space `Spf ℤ_p`. -/
abbrev spfSpace : TopCat.{0} := TopCat.of (FormalSpectrum ℤ_[p])

/-- `ℤ_p` as a topological ring. -/
abbrev zpRing : TopCommRingCat.{0} := TopCommRingCat.of ℤ_[p]

theorem mem_top : closedPt p ∈ (⊤ : Opens (spfSpace p)) := trivial

/-- The structure sheaf of `Spf ℤ_p`: the skyscraper sheaf `ℤ_p` at the point `(p)`. -/
def spfSheaf : TopCat.Sheaf TopCommRingCat.{0} (spfSpace p) :=
  skyscraperSheaf (closedPt p : spfSpace p) (zpRing p)

/-- `𝒪(U) = ℤ_p` for `U ∋ (p)`. -/
def objIso (U : Opens (spfSpace p)) (h : closedPt p ∈ U) :
    (spfSheaf p).presheaf.obj (op U) ≅ zpRing p :=
  eqToIso (if_pos h)

/-- `𝒪(U)` is the zero ring for `U ∌ (p)`. -/
def objIsoTerminal (U : Opens (spfSpace p)) (h : closedPt p ∉ U) :
    (spfSheaf p).presheaf.obj (op U) ≅ ⊤_ TopCommRingCat.{0} :=
  eqToIso (if_neg h)

/-- Restrictions are the identity of `ℤ_p`. -/
theorem map_objIso {U V : Opens (spfSpace p)} (i : V ≤ U) (hV : closedPt p ∈ V) :
    (spfSheaf p).presheaf.map (homOfLE i).op ≫ (objIso p V hV).hom = (objIso p U (i hV)).hom := by
  change (skyscraperPresheaf _ _).map _ ≫ _ = _
  rw [skyscraperPresheaf_map, dif_pos hV]
  change eqToHom _ ≫ eqToHom (if_pos hV) = eqToHom (if_pos (i hV))
  rw [eqToHom_trans]

theorem objIso_inv_hom (U : Opens (spfSpace p)) (h : closedPt p ∈ U) (s) :
    (objIso p U h).inv.1 ((objIso p U h).hom.1 s) = s :=
  congrArg (fun φ : (spfSheaf p).presheaf.obj (op U) ⟶ (spfSheaf p).presheaf.obj (op U) => φ.1 s)
    (objIso p U h).hom_inv_id

theorem objIso_hom_inv (U : Opens (spfSpace p)) (h : closedPt p ∈ U) (a : ℤ_[p]) :
    (objIso p U h).hom.1 ((objIso p U h).inv.1 a) = a :=
  congrArg (fun φ : zpRing p ⟶ zpRing p => φ.1 a) (objIso p U h).inv_hom_id

/-- A ring hom between adic rings mapping one ideal of definition into the other is
continuous. -/
theorem continuous_of_map_le {R S : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] {I : Ideal R} {J : Ideal S}
    (hI : IsAdic I) (hJ : IsAdic J) (g : R →+* S) (h : I.map g ≤ J) : Continuous g := by
  have bI : (𝓝 (0 : R)).HasBasis (fun _ : ℕ => True) fun n => ((I ^ n : Ideal R) : Set R) :=
    hI ▸ Ideal.hasBasis_nhds_zero_adic I
  have bJ : (𝓝 (0 : S)).HasBasis (fun _ : ℕ => True) fun n => ((J ^ n : Ideal S) : Set S) :=
    hJ ▸ Ideal.hasBasis_nhds_zero_adic J
  refine continuous_of_continuousAt_zero g ?_
  rw [ContinuousAt, map_zero]
  refine (bI.tendsto_iff bJ).2 fun n _ => ⟨n, trivial, fun x hx => ?_⟩
  have : g x ∈ (I ^ n).map g := Ideal.mem_map_of_mem g hx
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono h n this

variable {p}

/-- For `f ∈ I`, `A[1/f]^` is the zero ring (`I·A[1/f] = A[1/f]`). -/
theorem subsingleton_completedAway_of_mem {A : Type} [CommRing A] {I : Ideal A} {f : A}
    (hf : f ∈ I) : Subsingleton (FormalSpectrum.completedAway I f) := by
  let := FormalSpectrum.adicAway I f
  change Subsingleton (UniformSpace.Completion (Localization.Away f))
  have hi : (WithIdeal.i : Ideal (Localization.Away f)) = ⊤ := by
    change I.map (algebraMap A (Localization.Away f)) = ⊤
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf)
      (IsLocalization.Away.algebraMap_isUnit f)
  have hnhds : ∀ y : Localization.Away f, 𝓝 y = ⊤ := fun y =>
    top_unique ((Ideal.hasBasis_nhds_adic _ y).ge_iff.2 fun n _ => by
      simp only [hi, Ideal.top_pow, Submodule.top_coe, Set.image_univ, Filter.mem_top]
      exact Set.eq_univ_of_forall fun z => ⟨-y + z, add_neg_cancel_left y z⟩)
  have hcoe : ∀ y z : Localization.Away f,
      (y : UniformSpace.Completion (Localization.Away f)) = z := fun y z =>
    (Inseparable.map ((hnhds y).trans (hnhds z).symm : Inseparable y z)
      (UniformSpace.Completion.continuous_coe _)).eq
  exact ⟨fun a b => UniformSpace.Completion.induction_on₂ a b
    (isClosed_eq continuous_fst continuous_snd) hcoe⟩

section Unit

variable (f : ℤ_[p]) (hf : IsUnit f)

/-- `ℤ_p ≅ ℤ_p[1/f]` for `f` a unit. -/
def atUnit : ℤ_[p] ≃ₐ[ℤ_[p]] Localization.Away f :=
  IsLocalization.atUnit ℤ_[p] (Localization.Away f) f hf

theorem atUnit_symm_algebraMap (a : ℤ_[p]) :
    (atUnit f hf).symm (algebraMap ℤ_[p] (Localization.Away f) a) = a :=
  (AlgEquiv.symm_apply_eq _).2 ((atUnit f hf).commutes a).symm

theorem algebraMap_atUnit_symm (l : Localization.Away f) :
    algebraMap ℤ_[p] (Localization.Away f) ((atUnit f hf).symm l) = l :=
  ((atUnit f hf).commutes _).symm.trans ((atUnit f hf).apply_symm_apply l)

theorem continuous_algebraMap_away :
    letI := FormalSpectrum.adicAway (idealP p) f
    Continuous (algebraMap ℤ_[p] (Localization.Away f)) :=
  letI := FormalSpectrum.adicAway (idealP p) f
  continuous_of_map_le (isAdic_span_p p) rfl _ le_rfl

theorem continuous_atUnit_symm :
    letI := FormalSpectrum.adicAway (idealP p) f
    Continuous ((atUnit f hf).symm.toRingEquiv.toRingHom) := by
  let := FormalSpectrum.adicAway (idealP p) f
  refine continuous_of_map_le (J := idealP p) rfl (isAdic_span_p p) _ ?_
  change ((idealP p).map (algebraMap ℤ_[p] (Localization.Away f))).map _ ≤ _
  rw [Ideal.map_map]
  have : ((atUnit f hf).symm.toRingEquiv.toRingHom).comp (algebraMap ℤ_[p] _) = RingHom.id _ :=
    RingHom.ext (atUnit_symm_algebraMap f hf)
  rw [this, Ideal.map_id]

/-- `ℤ_p → ℤ_p[1/f]^`. -/
def zpToCompleted : zpRing p ⟶ FormalSpectrum.completedAway (idealP p) f :=
  letI := FormalSpectrum.adicAway (idealP p) f
  ⟨FormalSpectrum.toCompletedAway (idealP p) f,
    (UniformSpace.Completion.continuous_coe _).comp (continuous_algebraMap_away f)⟩

/-- `ℤ_p[1/f]^ → ℤ_p`, extending `ℤ_p[1/f] ≅ ℤ_p` by continuity. -/
def completedToZp : FormalSpectrum.completedAway (idealP p) f ⟶ zpRing p :=
  letI := FormalSpectrum.adicAway (idealP p) f
  ⟨UniformSpace.Completion.extensionHom _ (continuous_atUnit_symm f hf),
    UniformSpace.Completion.continuous_extension⟩

/-- `ℤ_p ≅ ℤ_p[1/f]^` for `f` a unit. -/
def zpIsoCompleted : zpRing p ≅ FormalSpectrum.completedAway (idealP p) f where
  hom := zpToCompleted f
  inv := completedToZp f hf
  hom_inv_id := by
    let := FormalSpectrum.adicAway (idealP p) f
    refine Subtype.ext (RingHom.ext fun a => ?_)
    change UniformSpace.Completion.extensionHom _ (continuous_atUnit_symm f hf)
      ((algebraMap ℤ_[p] (Localization.Away f) a : Localization.Away f) :
        UniformSpace.Completion (Localization.Away f)) = a
    rw [UniformSpace.Completion.extensionHom_coe]
    exact atUnit_symm_algebraMap f hf a
  inv_hom_id := by
    let := FormalSpectrum.adicAway (idealP p) f
    refine Subtype.ext (RingHom.ext fun x => ?_)
    change ((algebraMap ℤ_[p] (Localization.Away f)
      (UniformSpace.Completion.extensionHom _ (continuous_atUnit_symm f hf) x) :
        Localization.Away f) : UniformSpace.Completion (Localization.Away f)) = x
    refine UniformSpace.Completion.induction_on x (isClosed_eq ?_ continuous_id) fun l => ?_
    · exact (UniformSpace.Completion.continuous_coe _).comp
        ((continuous_algebraMap_away f).comp UniformSpace.Completion.continuous_extension)
    · rw [UniformSpace.Completion.extensionHom_coe]
      exact congrArg _ (algebraMap_atUnit_symm f hf l)

end Unit

variable (p)

/-- A non-unit of `ℤ_p` lies in `(p)`. -/
theorem mem_idealP_of_not_isUnit {f : ℤ_[p]} (hf : ¬ IsUnit f) : f ∈ idealP p := by
  show f ∈ Ideal.span {(p : ℤ_[p])}
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact (IsLocalRing.mem_maximalIdeal _).2 hf

/-- `𝒪(D(f)) ≅ ℤ_p[1/f]^`: `ℤ_p` for `f` a unit, the zero ring otherwise. -/
def basicOpenIso (f : ℤ_[p]) : (spfSheaf p).presheaf.obj (op (FormalSpectrum.basicOpen f)) ≅
    FormalSpectrum.completedAway (idealP p) f :=
  if hf : IsUnit f then objIso p _ ((mem_basicOpen_iff p f).2 hf) ≪≫ zpIsoCompleted f hf
  else
    haveI := subsingleton_completedAway_of_mem (mem_idealP_of_not_isUnit p hf)
    objIsoTerminal p _ (mt (mem_basicOpen_iff p f).1 hf) ≪≫ isoOfSubsingleton _ _

theorem basicOpenIso_toΓ (f : ℤ_[p]) : (basicOpenIso p f).hom.1.comp
    (((spfSheaf p).presheaf.map
      (homOfLE le_top : FormalSpectrum.basicOpen f ⟶ ⊤).op).1.comp
        (objIso p ⊤ (mem_top p)).inv.1) =
      FormalSpectrum.toCompletedAway (idealP p) f := by
  by_cases hf : IsUnit f
  · rw [basicOpenIso, dif_pos hf]
    have h := map_objIso p (le_top : FormalSpectrum.basicOpen f ≤ ⊤)
      ((mem_basicOpen_iff p f).2 hf)
    change ((objIso p ⊤ (mem_top p)).inv ≫ (spfSheaf p).presheaf.map (homOfLE le_top).op ≫
      (objIso p _ ((mem_basicOpen_iff p f).2 hf)).hom ≫ (zpIsoCompleted f hf).hom).1 = _
    rw [reassoc_of% h, Iso.inv_hom_id_assoc]
    rfl
  · have := subsingleton_completedAway_of_mem (mem_idealP_of_not_isUnit p hf)
    exact RingHom.ext fun _ => Subsingleton.elim _ _

/-- The structure sheaf of `Spf ℤ_p`, `(p)` the ideal of definition. -/
def structureSheaf : FormalSpectrum.StructureSheaf ℤ_[p] (idealP p) (isAdic_span_p p) where
  sheaf := spfSheaf p
  toΓ := (objIso p ⊤ (mem_top p)).inv.1
  basicOpenIso := basicOpenIso p
  basicOpenIso_toΓ := basicOpenIso_toΓ p

/-- `𝒪(Spf ℤ_p) = ℤ_p`, for every structure sheaf of `Spf ℤ_p` (not only
`structureSheaf`): `𝒪(Spf ℤ_p) = 𝒪(D(1)) ≅ ℤ_p[1/1]^ ≅ ℤ_p`. -/
theorem nonempty_top_iso (S : FormalSpectrum.StructureSheaf ℤ_[p] (idealP p) (isAdic_span_p p)) :
    Nonempty (S.sheaf.presheaf.obj (op ⊤) ≅ TopCommRingCat.of ℤ_[p]) :=
  ⟨S.sheaf.presheaf.mapIso (eqToIso (FormalSpectrum.basicOpen_one (A := ℤ_[p]))).op ≪≫
    S.basicOpenIso 1 ≪≫ (zpIsoCompleted (p := p) 1 isUnit_one).symm⟩

/-- The affine chart `Spf ℤ_p` of itself (`U = ⊤`). -/
def spfChart : FormalScheme.AffineChart (structureSheaf p).toSheafedSpace where
  U := ⊤
  A := ℤ_[p]
  I := idealP p
  isAdic := isAdic_span_p p
  fg := ⟨{(p : ℤ_[p])}, by rw [Finset.coe_singleton]⟩
  S := structureSheaf p
  iso := SheafedSpace.restrictTopIso _

/-- The formal scheme `Spf ℤ_p`. -/
def spfFormalScheme : FormalScheme.{0} where
  toSheafedSpace := (structureSheaf p).toSheafedSpace
  exists_affineChart _ := ⟨spfChart p, trivial⟩

/-- The continuous structure map `ℤ_p → 𝒪(Spf ℤ_p)`. -/
def sigma : ℤ_[p] →+* (spfFormalScheme p).presheaf.obj (op ⊤) :=
  (objIso p ⊤ (mem_top p)).inv.1

theorem continuous_sigma : Continuous (sigma p) := (objIso p ⊤ (mem_top p)).inv.2

/-- `Spf ℤ_p` is locally formally of finite type over `ℤ_p`. -/
theorem isLocallyFormallyOfFiniteType : (spfFormalScheme p).IsLocallyFormallyOfFiniteType p :=
  fun _ => ⟨spfChart p, trivial, Algebra.id _, Algebra.isFormallyOfFiniteType_padicInt p⟩

section IntegralPoint

variable (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- `𝒪(U) = ℤ_p → ℚ_p → K`. -/
def pointApp (U : Opens (spfSpace p)) (h : closedPt p ∈ U) :
    (spfFormalScheme p).presheaf.obj (op U) →+* K :=
  (algebraMap ℚ_[p] K).comp (PadicInt.Coe.ringHom.comp (objIso p U h).hom.1)

theorem pointApp_map (U V : Opens (spfSpace p)) (hV : closedPt p ∈ V) (i : V ≤ U) (s) :
    pointApp p K V hV (((spfFormalScheme p).presheaf.map (homOfLE i).op).1 s) =
      pointApp p K U (i hV) s :=
  congrArg (fun z : ℤ_[p] => algebraMap ℚ_[p] K (z : ℚ_[p]))
    (congrArg (fun φ : _ ⟶ zpRing p => φ.1 s) (map_objIso p i hV))

/-- The `K°`-point of `Spf ℤ_p` given by `ℤ_p → K`, at the point `(p)`. -/
def integralPoint : (spfFormalScheme p).IntegralPoint p (sigma p) K where
  pt := closedPt p
  app := pointApp p K
  continuous_app U h := (continuous_algebraMap ℚ_[p] K).comp
    (continuous_subtype_val.comp (objIso p U h).hom.2)
  norm_app_le U h s := by
    simp only [pointApp, RingHom.comp_apply, norm_algebraMap']
    exact PadicInt.norm_le_one _
  app_map U V hV i s := pointApp_map p K U V hV i s
  isUnit_germ U h s hs := by
    simp only [pointApp, RingHom.comp_apply, norm_algebraMap'] at hs
    have hz : IsUnit ((objIso p U h).hom.1 s) := PadicInt.isUnit_iff.2 hs
    have hs' : IsUnit s := by
      rw [← objIso_inv_hom p U h s]
      exact hz.map _
    exact hs'.map (TopCat.Presheaf.germ
      ((spfFormalScheme p).presheaf ⋙ forget₂ TopCommRingCat CommRingCat) U (closedPt p) h).hom
  app_σ a := congrArg (fun z : ℤ_[p] => algebraMap ℚ_[p] K (z : ℚ_[p]))
    (objIso_hom_inv p ⊤ (mem_top p) a)

/-- Every `K°`-point of `Spf ℤ_p` is the structure map `ℤ_p → K`. -/
theorem IntegralPoint.app_eq (P : (spfFormalScheme p).IntegralPoint p (sigma p) K)
    (U : Opens (spfSpace p)) (hU : P.pt ∈ U) (s) :
    P.app U hU s = pointApp p K U (eq_closedPt p P.pt ▸ hU) s := by
  have hU' : closedPt p ∈ U := eq_closedPt p P.pt ▸ hU
  have hinj : Function.Injective (objIso p U hU').hom.1 :=
    Function.LeftInverse.injective (objIso_inv_hom p U hU')
  have h2 : (objIso p U hU').hom.1 (((spfSheaf p).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).1
      ((objIso p ⊤ (mem_top p)).inv.1 ((objIso p U hU').hom.1 s))) = (objIso p U hU').hom.1 s :=
    (congrArg (fun φ : _ ⟶ zpRing p => φ.1 ((objIso p ⊤ (mem_top p)).inv.1
      ((objIso p U hU').hom.1 s))) (map_objIso p le_top hU')).trans (objIso_hom_inv p ⊤ _ _)
  have hs : ((spfFormalScheme p).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).1
      (sigma p ((objIso p U hU').hom.1 s)) = s := hinj h2
  calc P.app U hU s = P.app U hU (((spfFormalScheme p).presheaf.map
        (homOfLE (le_top : U ≤ ⊤)).op).1 (sigma p ((objIso p U hU').hom.1 s))) :=
        congrArg _ hs.symm
    _ = P.app ⊤ trivial (sigma p ((objIso p U hU').hom.1 s)) := P.app_map ⊤ U hU le_top _
    _ = algebraMap ℚ_[p] K ((objIso p U hU').hom.1 s) := P.app_σ _
    _ = pointApp p K U hU' s := rfl

instance : Subsingleton ((spfFormalScheme p).IntegralPoint p (sigma p) K) := ⟨fun P Q => by
  rcases P with ⟨x, a, h1, h2, h3, h4, h5⟩
  rcases Q with ⟨y, b, h1', h2', h3', h4', h5'⟩
  have hP := IntegralPoint.app_eq p K ⟨x, a, h1, h2, h3, h4, h5⟩
  have hQ := IntegralPoint.app_eq p K ⟨y, b, h1', h2', h3', h4', h5'⟩
  obtain rfl : x = y := (eq_closedPt p x).trans (eq_closedPt p y).symm
  obtain rfl : a = b := funext fun U => funext fun hU => RingHom.ext fun s =>
    (hP U hU s).trans (hQ U hU s).symm
  rfl⟩

end IntegralPoint

/-- The two-point indiscrete space. -/
def indiscreteBool : TopCat.{0} := @TopCat.of Bool ⊤

/-- The skyscraper sheaf `ℤ` at a point of the two-point indiscrete space: a topologically ringed
space that is not a formal scheme. -/
def indiscreteSheafedSpace : SheafedSpace.{1, 0, 0} TopCommRingCat.{0} :=
  ⟨⟨indiscreteBool, skyscraperPresheaf (C := TopCommRingCat.{0}) (X := indiscreteBool) true
    (TopCommRingCat.of ℤ)⟩, (skyscraperSheaf _ _).2⟩

theorem not_isFormalScheme_indiscrete :
    ¬ ∃ Y : FormalScheme.{0}, Y.toSheafedSpace = indiscreteSheafedSpace :=
  FormalScheme.not_exists_of_not_t0 _ (x := (true : Bool)) (y := (false : Bool))
    Bool.noConfusion fun U => by
      have hU : @IsOpen Bool ⊤ U.1 := U.2
      rcases (@TopologicalSpace.isOpen_top_iff Bool U.1).1 hU with h | h
      · exact iff_of_false (fun hx : true ∈ U.1 => by rw [h] at hx; exact hx)
          (fun hx : false ∈ U.1 => by rw [h] at hx; exact hx)
      · exact iff_of_true (show true ∈ U.1 by rw [h]; trivial)
          (show false ∈ U.1 by rw [h]; trivial)

/-- The empty topologically ringed space (the zero ring over `∅`). -/
def emptySheafedSpace : SheafedSpace.{1, 0, 0} TopCommRingCat.{0} :=
  ⟨⟨TopCat.of PEmpty, (Functor.const _).obj zeroTopRing⟩,
    TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete (Subsingleton.elim _ _) _
      isTerminalZeroTopRing⟩

instance : IsEmpty emptySheafedSpace.carrier := inferInstanceAs (IsEmpty PEmpty)

/-- The empty formal scheme. -/
def emptyFormalScheme : FormalScheme.{0} := ⟨emptySheafedSpace, fun x => isEmptyElim x⟩

instance : IsEmpty emptyFormalScheme.carrier := inferInstanceAs (IsEmpty PEmpty)

/-- The whole of `ℤ_p` is a ring of definition of `ℤ_p`, by the ideal `(p)`. -/
theorem isRingOfDefinition_top_padicInt : (⊤ : Subring ℤ_[p]).IsRingOfDefinition := by
  have hI := isAdic_span_p p
  let e : (⊤ : Subring ℤ_[p]) ≃+* ℤ_[p] := Subring.topEquiv
  have key : ∀ n : ℕ,
      ((Ideal.span {(⟨p, trivial⟩ : (⊤ : Subring ℤ_[p]))} ^ n : Ideal (⊤ : Subring ℤ_[p])) :
        Set (⊤ : Subring ℤ_[p])) =
        Subtype.val ⁻¹' ((Ideal.span {(p : ℤ_[p])} ^ n : Ideal ℤ_[p]) : Set ℤ_[p]) := by
    intro n
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    rw [← map_dvd_iff e]
    rfl
  refine ⟨isOpen_univ, Ideal.span {⟨p, trivial⟩}, ⟨{⟨p, trivial⟩}, by rw [Finset.coe_singleton]⟩,
    ?_⟩
  rw [isAdic_iff] at hI ⊢
  refine ⟨fun n => (key n).symm ▸ (hI.1 n).preimage continuous_subtype_val, fun s hs => ?_⟩
  obtain ⟨u, hu, hus⟩ := mem_nhds_subtype _ _ _ |>.1 hs
  obtain ⟨n, hn⟩ := hI.2 u hu
  exact ⟨n, (key n).symm ▸ (Set.preimage_mono hn).trans hus⟩

/-- The Huber pair `(ℤ_p, ℤ_p)`. -/
def padicIntPair : HuberPair ℤ_[p] where
  isHuberRing := { exists_isRingOfDefinition := ⟨⊤, isRingOfDefinition_top_padicInt p⟩ }
  plus := ⊤
  isRingOfIntegralElements := by
    refine ⟨isOpen_univ, ?_, fun x _ U hU => ?_⟩
    · rw [isIntegrallyClosedIn_iff]
      exact ⟨fun _ _ h => Subtype.ext h, fun {x} _ => ⟨⟨x, trivial⟩, rfl⟩⟩
    · obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 hU
      refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun v hv y ⟨n, hn⟩ => hU ?_⟩
      subst hn
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      rw [norm_mul]
      calc ‖v‖ * ‖x ^ n‖ ≤ ‖v‖ * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg v)
        _ < ε := by rwa [mul_one]

/-- `Spf ℤ_p` is locally noetherian. -/
theorem isLocallyNoetherian_spfFormalScheme : (spfFormalScheme p).IsLocallyNoetherian :=
  fun _ => ⟨spfChart p, trivial, inferInstanceAs (IsNoetherianRing ℤ_[p])⟩

/-- `Spf ℤ_p` in the domain of `X ↦ X^ad`. -/
def spfNoetherian : ObjectProperty.FullSubcategory FormalScheme.IsLocallyNoetherian.{0} :=
  ⟨spfFormalScheme p, isLocallyNoetherian_spfFormalScheme p⟩

/-- Any `X ↦ X^ad` makes the structure presheaf of `Spa(ℤ_p, ℤ_p)` a sheaf (it is the restriction
of the sheaf of `(Spf ℤ_p)^ad`): Huber's theorem, in Canon or Mathlib nowhere else. -/
theorem isSheaf_padicIntPair_of_adicSpaceFunctor (F : FormalScheme.AdicSpaceFunctor.{0}) :
    (Spa.structurePresheaf (padicIntPair p)).IsSheaf := by
  obtain ⟨e, -⟩ := F.chartIso (spfNoetherian p) (spfChart p) (padicIntPair p) rfl
  have := PresheafedSpace.c_isIso_of_iso e.hom
  exact TopCat.Presheaf.isSheaf_of_iso (asIso e.hom.c).symm
    (TopCat.Sheaf.pushforward_sheaf_of_sheaf e.hom.base
      ((F.functor.obj (spfNoetherian p)).toSheafedSpace.restrict _).IsSheaf)

/-- Every point `v` of `(Spf ℤ_p)^ad ≅ Spa(ℤ_p, ℤ_p)` has `|p(v)| < 1`: it lies over the point
`(p)` of `Spf ℤ_p`. -/
theorem exists_vlt_one_of_adicSpaceFunctor (F : FormalScheme.AdicSpaceFunctor.{0}) :
    ∃ e : (F.functor.obj (spfNoetherian p)).toPresheafedSpace.restrict
        ((Opens.map (F.toFormal (spfNoetherian p)).base).obj (spfChart p).U).isOpenEmbedding ≅
      ⟨TopCat.of (Spa (padicIntPair p)), Spa.structurePresheaf (padicIntPair p)⟩,
      ∀ y, ¬ (e.hom.base y).1.vle 1 (p : ℤ_[p]) := by
  obtain ⟨e, he⟩ := F.chartIso (spfNoetherian p) (spfChart p) (padicIntPair p) rfl
  refine ⟨e, fun y => ?_⟩
  have h : (p : ℤ_[p]) ∈ ((spfChart p).iso.hom.hom.base
      ⟨(F.toFormal (spfNoetherian p)).base y.1, y.2⟩ : FormalSpectrum ℤ_[p]).1.asIdeal :=
    FormalSpectrum.le_asIdeal (isAdic_span_p p) _ (Ideal.subset_span (Set.mem_singleton _))
  exact (Set.ext_iff.1 (he y).1 _).1 h

/-- `ℤ_p → 𝒪(∅) = 0`. -/
def sigmaEmpty : ℤ_[p] →+* emptyFormalScheme.presheaf.obj (op ⊤) :=
  haveI : Subsingleton (emptyFormalScheme.presheaf.obj (op ⊤)) :=
    inferInstanceAs (Subsingleton PUnit)
  ringHomToSubsingleton _ _

theorem continuous_sigmaEmpty : Continuous (sigmaEmpty p) :=
  continuous_of_const fun _ _ => Subsingleton.elim (α := PUnit) _ _

theorem isLocallyFormallyOfFiniteType_empty : emptyFormalScheme.IsLocallyFormallyOfFiniteType p :=
  fun x => isEmptyElim x

/-- The restriction `(U → R) → (V → R)`. -/
def piRestrict {T : Type} (R : TopCommRingCat.{0}) {U V : Set T} (h : V ⊆ U) :
    (U → R) →+* (V → R) :=
  RingHom.pi fun v => Pi.evalRingHom (fun _ : U => R) ⟨v.1, h v.2⟩

/-- The presheaf `U ↦ (U → R)` of all `R`-valued functions, with the product topology. -/
def piPresheaf (T : TopCat.{0}) (R : TopCommRingCat.{0}) :
    TopCat.Presheaf TopCommRingCat.{0} T where
  obj U := TopCommRingCat.of (U.unop → R)
  map i := ⟨piRestrict R i.unop.le, continuous_pi fun _ => continuous_apply _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Functions glue, and a map into a product is continuous iff its coordinates are: the presheaf of
all functions is a sheaf of topological rings. -/
theorem piPresheaf_isSheaf (T : TopCat.{0}) (R : TopCommRingCat.{0}) :
    (piPresheaf T R).IsSheaf := by
  intro E U S hS x hx
  have hc : ∀ u : (U : Set T), ∃ (V : Opens T) (f : V ⟶ U), S f ∧ u.1 ∈ V :=
    fun u => hS u.1 u.2
  choose V f hf hu using hc
  have key : ∀ {W : Opens T} (g : W ⟶ U) (hg : S g) (e : E) (w : W),
      (x g hg).1 e w = (x (f ⟨w.1, g.le w.2⟩) (hf _)).1 e ⟨w.1, hu ⟨w.1, g.le w.2⟩⟩ := by
    intro W g hg e w
    set u : (U : Set T) := ⟨w.1, g.le w.2⟩
    have h := hx (homOfLE (inf_le_left : W ⊓ V u ≤ W)) (homOfLE inf_le_right) hg (hf u)
      (Subsingleton.elim _ _)
    have h' : x g hg ≫ (piPresheaf T R).map (homOfLE (inf_le_left : W ⊓ V u ≤ W)).op =
        x (f u) (hf u) ≫ (piPresheaf T R).map (homOfLE (inf_le_right : W ⊓ V u ≤ V u)).op := h
    exact congrArg (fun φ : E ⟶ (piPresheaf T R).obj (op (W ⊓ V u)) =>
      φ.1 e ⟨w.1, w.2, hu u⟩) h'
  let t : E →+* (piPresheaf T R).obj (op U) :=
    RingHom.pi fun u => (Pi.evalRingHom _ ⟨u.1, hu u⟩).comp (x (f u) (hf u)).1
  have ht : Continuous t := continuous_pi fun u =>
    show Continuous fun e => (x (f u) (hf u)).1 e ⟨u.1, hu u⟩ from
      (continuous_apply _).comp (x (f u) (hf u)).2
  refine ⟨⟨t, ht⟩, fun W g hg => ?_, fun t₂ ht₂ => ?_⟩
  · refine Subtype.ext (RingHom.ext fun e => funext fun w => ?_)
    exact (key g hg e w).symm
  · refine Subtype.ext (RingHom.ext fun e => funext fun u => ?_)
    have := congrArg (fun φ : E ⟶ (piPresheaf T R).obj (op (V u)) => φ.1 e ⟨u.1, hu u⟩)
      (ht₂ (f u) (hf u))
    exact this

/-- The two points `Bool`, discrete. -/
abbrev twoPt : TopCat.{0} := TopCat.of Bool

/-- `Spf ℤ_p ⊔ Spf ℤ_p` as a topologically ringed space: `𝒪(U) = ℤ_p^U`. -/
abbrev twoSheafedSpace : SheafedSpace.{1, 0, 0} TopCommRingCat.{0} :=
  ⟨⟨twoPt, piPresheaf twoPt (zpRing p)⟩, piPresheaf_isSheaf _ _⟩

/-- The open point `{b}`. -/
def ptOpen (b : Bool) : Opens twoPt := ⟨{b}, isOpen_discrete _⟩

/-- `{b} ≅ Spf ℤ_p` as spaces. -/
def ptHomeo (b : Bool) : (TopCat.of (ptOpen b)) ≅ TopCat.of (FormalSpectrum ℤ_[p]) :=
  TopCat.isoOfHomeo
    { toFun := fun _ => closedPt p
      invFun := fun _ => ⟨b, rfl⟩
      left_inv := fun x => Subtype.ext x.2.symm
      right_inv := fun x => (eq_closedPt p x).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

/-- `ℤ_p^S ≅ ℤ_p` for `S` a singleton. -/
def piSingletonIso {S : Set Bool} (b : Bool) (hb : S = {b}) :
    TopCommRingCat.of (S → ℤ_[p]) ≅ zpRing p where
  hom := ⟨Pi.evalRingHom _ ⟨b, hb ▸ rfl⟩, continuous_apply _⟩
  inv := ⟨Pi.constRingHom _ _, continuous_pi fun _ => continuous_id⟩
  hom_inv_id := Subtype.ext (RingHom.ext fun s => funext fun x =>
    congrArg s (Subtype.ext ((hb ▸ x.2 : x.1 ∈ ({b} : Set Bool)).symm)))
  inv_hom_id := rfl

instance (S : Set Bool) [IsEmpty S] : Subsingleton (TopCommRingCat.of (S → ℤ_[p])) :=
  inferInstanceAs (Subsingleton (S → ℤ_[p]))

instance (U : Opens (spfSpace p)) : Decidable (closedPt p ∈ U) := Classical.propDecidable _

/-- The components of the chart `𝒪|_{b} ≅ 𝒪_{Spf ℤ_p}`. -/
def chartApp (b : Bool) (W : Opens (FormalSpectrum ℤ_[p])) :
    ((ptHomeo p b).hom _* ((twoSheafedSpace p).restrict (ptOpen b).isOpenEmbedding).presheaf).obj
      (op W) ≅ (spfSheaf p).presheaf.obj (op W) :=
  if h : closedPt p ∈ W then
    piSingletonIso p b (Set.ext fun x => ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ y.2, fun hx =>
      ⟨⟨b, rfl⟩, h, (Set.mem_singleton_iff.1 hx).symm⟩⟩) ≪≫ (objIso p W h).symm
  else
    haveI : IsEmpty (((ptOpen b).isOpenEmbedding.functor.obj
        ((Opens.map (ptHomeo p b).hom).obj W) : Opens twoPt) : Set Bool) :=
      ⟨fun ⟨_, ⟨y, hy, _⟩⟩ => h hy⟩
    haveI : Subsingleton (((ptHomeo p b).hom _*
        ((twoSheafedSpace p).restrict (ptOpen b).isOpenEmbedding).presheaf).obj (op W)) :=
      inferInstanceAs (Subsingleton ((((ptOpen b).isOpenEmbedding.functor.obj
        ((Opens.map (ptHomeo p b).hom).obj W) : Opens twoPt) : Set Bool) → ℤ_[p]))
    haveI : Subsingleton ((spfSheaf p).presheaf.obj (op W)) := ⟨fun a c => by
      have h1 : ∀ z, (objIsoTerminal p W h).inv.1 ((objIsoTerminal p W h).hom.1 z) = z :=
        fun z => congrArg (fun φ : (spfSheaf p).presheaf.obj (op W) ⟶
          (spfSheaf p).presheaf.obj (op W) => φ.1 z) (objIsoTerminal p W h).hom_inv_id
      rw [← h1 a, ← h1 c, Subsingleton.elim ((objIsoTerminal p W h).hom.1 a)]⟩
    isoOfSubsingleton _ _

theorem map_objIso_inv {U V : Opens (spfSpace p)} (i : V ≤ U) (hV : closedPt p ∈ V) (a : ℤ_[p]) :
    ((spfSheaf p).presheaf.map (homOfLE i).op).1 ((objIso p U (i hV)).inv.1 a) =
      (objIso p V hV).inv.1 a := by
  have h := congrArg (fun φ : _ ⟶ zpRing p => φ.1 ((objIso p U (i hV)).inv.1 a)) (map_objIso p i hV)
  simp only at h
  rw [← objIso_inv_hom p V hV (((spfSheaf p).presheaf.map (homOfLE i).op).1 _)]
  change (objIso p V hV).inv.1 (((spfSheaf p).presheaf.map (homOfLE i).op ≫
    (objIso p V hV).hom).1 _) = _
  rw [h, objIso_hom_inv]

theorem subsingleton_obj {W : Opens (spfSpace p)} (h : closedPt p ∉ W) :
    Subsingleton ((spfSheaf p).presheaf.obj (op W)) := ⟨fun a c => by
  have h1 : ∀ z, (objIsoTerminal p W h).inv.1 ((objIsoTerminal p W h).hom.1 z) = z :=
    fun z => congrArg (fun φ : (spfSheaf p).presheaf.obj (op W) ⟶
      (spfSheaf p).presheaf.obj (op W) => φ.1 z) (objIsoTerminal p W h).hom_inv_id
  rw [← h1 a, ← h1 c, Subsingleton.elim ((objIsoTerminal p W h).hom.1 a)]⟩

/-- The chart `𝒪|_{b} ≅ 𝒪_{Spf ℤ_p}` on presheaves. -/
def chartNatIso (b : Bool) :
    (ptHomeo p b).hom _* ((twoSheafedSpace p).restrict (ptOpen b).isOpenEmbedding).presheaf ≅
      (spfSheaf p).presheaf :=
  NatIso.ofComponents (fun W => chartApp p b W.unop) fun {W W'} i => by
    have hle : W'.unop ≤ W.unop := leOfHom i.unop
    obtain rfl : i = (homOfLE hle).op := Subsingleton.elim _ _
    by_cases h' : closedPt p ∈ W'.unop
    · have h : closedPt p ∈ W.unop := hle h'
      refine Subtype.ext (RingHom.ext fun s => ?_)
      change (chartApp p b W'.unop).hom.1 _ = ((spfSheaf p).presheaf.map _).1
        ((chartApp p b W.unop).hom.1 s)
      simp only [chartApp, dif_pos h, dif_pos h']
      exact (map_objIso_inv p hle h' _).symm
    · have := subsingleton_obj p h'
      exact hom_ext_subsingleton _ _

/-- The chart `{b} ≅ Spf ℤ_p` of `Spf ℤ_p ⊔ Spf ℤ_p`. -/
def twoChart (b : Bool) : FormalScheme.AffineChart (twoSheafedSpace p) where
  U := ptOpen b
  A := ℤ_[p]
  I := idealP p
  isAdic := isAdic_span_p p
  fg := ⟨{(p : ℤ_[p])}, by rw [Finset.coe_singleton]⟩
  S := structureSheaf p
  iso := SheafedSpace.forgetToPresheafedSpace.preimageIso
    (PresheafedSpace.isoOfComponents (ptHomeo p b) (chartNatIso p b))

/-- The formal scheme `Spf ℤ_p ⊔ Spf ℤ_p` (that is, `Spf(ℤ_p × ℤ_p)`): two points. -/
abbrev twoFormalScheme : FormalScheme.{0} where
  toSheafedSpace := twoSheafedSpace p
  exists_affineChart b := ⟨twoChart p b, rfl⟩

/-- The diagonal `ℤ_p → ℤ_p × ℤ_p = 𝒪(Spf ℤ_p ⊔ Spf ℤ_p)`. -/
def sigmaTwo : ℤ_[p] →+* (twoFormalScheme p).presheaf.obj (op ⊤) := Pi.constRingHom _ _

theorem continuous_sigmaTwo : Continuous (sigmaTwo p) := continuous_pi fun _ => continuous_id

theorem isLocallyFormallyOfFiniteType_two : (twoFormalScheme p).IsLocallyFormallyOfFiniteType p :=
  fun b => ⟨twoChart p b, rfl, Algebra.id _, Algebra.isFormallyOfFiniteType_padicInt p⟩

section TwoPoints

variable (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- The `K°`-point of `Spf ℤ_p ⊔ Spf ℤ_p` at `b`: `𝒪(U) = ℤ_p^U → ℤ_p → K`, evaluation at `b`. -/
def twoIntegralPoint (b : Bool) : (twoFormalScheme p).IntegralPoint p (sigmaTwo p) K where
  pt := b
  app U h := (algebraMap ℚ_[p] K).comp (PadicInt.Coe.ringHom.comp
    (Pi.evalRingHom (fun _ : (U : Set Bool) => ℤ_[p]) ⟨b, h⟩))
  continuous_app _ _ := (continuous_algebraMap ℚ_[p] K).comp
    (continuous_subtype_val.comp (continuous_apply _))
  norm_app_le U h s := by
    simp only [RingHom.comp_apply, norm_algebraMap']
    exact PadicInt.norm_le_one _
  app_map _ _ _ _ _ := rfl
  isUnit_germ U h s hs := by
    simp only [RingHom.comp_apply, norm_algebraMap'] at hs
    let i : ptOpen b ⟶ U := homOfLE (Set.singleton_subset_iff.2 h)
    have hu : IsUnit (((twoFormalScheme p).presheaf.map i.op).1 s) :=
      Pi.isUnit_iff.2 fun y => by
        obtain rfl : y = ⟨b, rfl⟩ := Subtype.ext y.2
        exact PadicInt.isUnit_iff.2 hs
    convert hu.map (TopCat.Presheaf.germ ((twoFormalScheme p).presheaf ⋙
      forget₂ TopCommRingCat CommRingCat) (ptOpen b) b rfl).hom using 1
    exact (TopCat.Presheaf.germ_res_apply ((twoFormalScheme p).presheaf ⋙
      forget₂ TopCommRingCat CommRingCat) i b rfl s).symm
  app_σ _ := rfl

/-- Every `K°`-point of `Spf ℤ_p ⊔ Spf ℤ_p` is evaluation at its point. -/
theorem twoIntegralPoint_app (P : (twoFormalScheme p).IntegralPoint p (sigmaTwo p) K)
    (U : Opens twoPt) (hU : P.pt ∈ U) (s) : P.app U hU s = algebraMap ℚ_[p] K (s ⟨P.pt, hU⟩) := by
  have hle : ptOpen P.pt ≤ U := Set.singleton_subset_iff.2 hU
  rw [← P.app_map U (ptOpen P.pt) rfl hle s]
  have : ((twoFormalScheme p).presheaf.map (homOfLE hle).op).1 s =
      ((twoFormalScheme p).presheaf.map (homOfLE (le_top : ptOpen P.pt ≤ ⊤)).op).1
        (sigmaTwo p (s ⟨P.pt, hU⟩)) := funext fun y => by
    obtain ⟨y, rfl⟩ := y
    rfl
  rw [this, P.app_map ⊤ (ptOpen P.pt) rfl le_top, P.app_σ]

/-- `X(K°) ≃ {0, 1}` for `X = Spf ℤ_p ⊔ Spf ℤ_p`. -/
def twoIntegralPointEquiv : (twoFormalScheme p).IntegralPoint p (sigmaTwo p) K ≃ Bool where
  toFun P := P.pt
  invFun b := twoIntegralPoint p K b
  left_inv P := by
    have h := twoIntegralPoint_app p K P
    rcases P with ⟨x, a, h1, h2, h3, h4, h5⟩
    change twoIntegralPoint p K x = _
    unfold twoIntegralPoint
    congr
    exact funext fun U => funext fun hU => RingHom.ext fun s => (h U hU s).symm
  right_inv _ := rfl

end TwoPoints

/-- `Sp ℚ_p ⊔ Sp ℚ_p` (that is, `Sp(ℚ_p × ℚ_p)`): continuous functions on two discrete points. -/
abbrev spTwo : GRingedSpace ℚ_[p] := continuousGRingedSpace ℚ_[p] Bool

/-- Evaluation `C(U, ℚ_p) → ℚ_p` at a point of `U`. -/
def evalBool (U : Set Bool) (x : U) : C(U, ℚ_[p]) →ₐ[ℚ_[p]] ℚ_[p] where
  toFun g := g x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

section TwoPointsRigid

variable (K : Type) [Field K] [Algebra ℚ_[p] K]

/-- The `K`-point of `Sp ℚ_p ⊔ Sp ℚ_p` at `b`. -/
def spTwoPoint (b : Bool) : GRingedSpace.Point p (spTwo p) K where
  pt := b
  app U _ h := (Algebra.ofId ℚ_[p] K).comp (evalBool p U ⟨b, h⟩)
  app_map _ _ _ _ _ _ _ := rfl

theorem spTwoPoint_app (P : GRingedSpace.Point p (spTwo p) K) (U : Set Bool) (hU)
    (h : P.pt ∈ U) (g : C(U, ℚ_[p])) : P.app U hU h g = algebraMap ℚ_[p] K (g ⟨P.pt, h⟩) := by
  have hle : ({P.pt} : Set Bool) ≤ U := Set.singleton_subset_iff.2 h
  rw [← P.app_map U {P.pt} hU (isOpen_discrete _) rfl hle g]
  have : ((spTwo p).presheaf.map (homOfLE hle).op).hom g =
      algebraMap ℚ_[p] C(({P.pt} : Set Bool), ℚ_[p]) (g ⟨P.pt, h⟩) := ContinuousMap.ext fun y => by
    obtain ⟨y, rfl⟩ := y
    rw [Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
    rfl
  exact (congrArg (P.app {P.pt} (isOpen_discrete _) rfl) this).trans (AlgHom.commutes _ _)

/-- `X_η(K) ≃ {0, 1}` for `X_η = Sp ℚ_p ⊔ Sp ℚ_p`. -/
def spTwoPointEquiv : GRingedSpace.Point p (spTwo p) K ≃ Bool where
  toFun P := P.pt
  invFun b := spTwoPoint p K b
  left_inv P := by
    have h := spTwoPoint_app p K P
    rcases P with ⟨x, a, h1⟩
    change spTwoPoint p K x = _
    unfold spTwoPoint
    congr
    exact funext fun U => funext fun hU => funext fun hx => AlgHom.ext fun g => (h U hU hx g).symm
  right_inv _ := rfl

end TwoPointsRigid

/-- `Sp ℚ_p ⊔ Sp ℚ_p` is rigid-analytic: covered by the two affinoid points `Sp ℚ_p`. -/
theorem spTwo_isRigidAnalytic : (spTwo p).IsRigidAnalytic :=
  continuousGRingedSpace_isRigidAnalytic ℚ_[p] Bool

section GenericFibre

variable {p : ℕ} [Fact p.Prime]

/-- The preimages of the members of a family of opens cover the preimage of the union. -/
theorem sUnion_preimage_opens {S T : Type} [TopologicalSpace T] (b : S → T) (𝒱 : Set (Opens T)) :
    ⋃₀ ((fun V : Opens T => b ⁻¹' V) '' 𝒱) = b ⁻¹' (sSup 𝒱 : Opens T) := by
  ext x
  simp

section DiscretePoints

variable {X : FormalScheme.{0}} [DiscreteTopology X.carrier]

/-- The open point `{x}` of a formal scheme with discrete underlying space. -/
def openPoint (x : X.carrier) : Opens X.carrier :=
  ⟨{x}, isOpen_discrete _⟩

/-- A formal scheme `X` over `ℤ_p` with discrete underlying space is a disjoint union of copies of
`Spf ℤ_p`: at each point `x` the map `ℤ_p → 𝒪_X({x})` has a continuous inverse. -/
structure UnionOfPoints (σ : ℤ_[p] →+* X.presheaf.obj (op ⊤)) where
  /-- The inverse `𝒪_X({x}) → ℤ_p`. -/
  val (x : X.carrier) : X.presheaf.obj (op (openPoint x)) →+* ℤ_[p]
  /-- The inverse is continuous. -/
  continuous_val (x : X.carrier) : Continuous (val x)
  /-- It is a right inverse. -/
  map_σ_val (x : X.carrier) (s) :
    (X.presheaf.map (homOfLE (le_top : openPoint x ≤ ⊤)).op).1 (σ (val x s)) = s
  /-- It is a left inverse. -/
  val_map_σ (x : X.carrier) (a : ℤ_[p]) :
    val x ((X.presheaf.map (homOfLE (le_top : openPoint x ≤ ⊤)).op).1 (σ a)) = a

namespace UnionOfPoints

variable {σ : ℤ_[p] →+* X.presheaf.obj (op ⊤)} (D : UnionOfPoints σ)

/-- An open contains the open points of its elements. -/
theorem openPoint_le {V : Opens X.carrier} {x : X.carrier} (hx : x ∈ V) : openPoint x ≤ V :=
  Set.singleton_subset_iff.2 hx

/-- The value in `ℤ_p` of a function at a point. -/
def eval (V : Opens X.carrier) (x : X.carrier) (hx : x ∈ V) : X.presheaf.obj (op V) →+* ℤ_[p] :=
  (D.val x).comp (X.presheaf.map (homOfLE (openPoint_le hx)).op).1

/-- The value at a point is continuous. -/
theorem continuous_eval (V : Opens X.carrier) (x : X.carrier) (hx : x ∈ V) :
    Continuous (D.eval V x hx) :=
  (D.continuous_val x).comp (X.presheaf.map (homOfLE (openPoint_le hx)).op).2

omit [DiscreteTopology X.carrier] in
/-- Restricting twice is restricting once. -/
theorem map_map {U V W : Opens X.carrier} (i : V ≤ U) (j : W ≤ V) (s : X.presheaf.obj (op U)) :
    (X.presheaf.map (homOfLE j).op).1 ((X.presheaf.map (homOfLE i).op).1 s) =
      (X.presheaf.map (homOfLE (j.trans i)).op).1 s :=
  (congrArg (fun φ : X.presheaf.obj (op U) ⟶ X.presheaf.obj (op W) => φ.1 s)
    (X.presheaf.map_comp (homOfLE i).op (homOfLE j).op)).symm

/-- Restriction does not change the value at a point. -/
theorem eval_map {V W : Opens X.carrier} (i : W ≤ V) (x : X.carrier) (hx : x ∈ W)
    (s : X.presheaf.obj (op V)) :
    D.eval W x hx ((X.presheaf.map (homOfLE i).op).1 s) = D.eval V x (i hx) s :=
  congrArg (D.val x) (map_map i (openPoint_le hx) s)

/-- The constant function `a` has the value `a`. -/
theorem eval_σ (x : X.carrier) (a : ℤ_[p]) : D.eval ⊤ x trivial (σ a) = a :=
  D.val_map_σ x a

/-- A function is, at each point, the constant function with its value there. -/
theorem map_openPoint (V : Opens X.carrier) (x : X.carrier) (hx : x ∈ V)
    (s : X.presheaf.obj (op V)) : (X.presheaf.map (homOfLE (openPoint_le hx)).op).1 s =
      (X.presheaf.map (homOfLE (le_top : openPoint x ≤ ⊤)).op).1 (σ (D.eval V x hx s)) :=
  (D.map_σ_val x _).symm

/-- The function on the open `V` with values in `ℚ_p` given by a section. -/
def toFunction (V : Opens X.carrier) :
    X.presheaf.obj (op V) →+* C((V : Set X.carrier), ℚ_[p]) where
  toFun s := ⟨fun x => (D.eval V x x.2 s : ℚ_[p]), continuous_of_discreteTopology⟩
  map_one' := ContinuousMap.ext fun x => by simp
  map_mul' s t := ContinuousMap.ext fun x => by simp
  map_zero' := ContinuousMap.ext fun x => by simp
  map_add' s t := ContinuousMap.ext fun x => by simp

/-- The specialisation map from the disjoint union of copies of `Sp ℚ_p`. -/
def sp : MapToFormal p (continuousGRingedSpace ℚ_[p] X.carrier) X σ where
  base x := x
  isAdmissibleOpen V := V.isOpen
  isAdmissibleCovering 𝒱 := by
    refine ⟨(sSup 𝒱).isOpen, ?_, ?_⟩
    · rintro _ ⟨V, -, rfl⟩
      exact V.isOpen
    · exact sUnion_preimage_opens (fun x => x) 𝒱
  app V := D.toFunction V
  app_map i s := ContinuousMap.ext fun x =>
    congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) (D.eval_map i x.1 x.2 s)
  app_σ a := ContinuousMap.ext fun x =>
    (congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) (D.eval_σ x.1 a)).trans
      (algebraMap_continuousMap_apply _ x).symm

/-- A `K°`-point of the formal scheme evaluates functions at its point. -/
theorem integralPoint_app {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (Q : X.IntegralPoint p σ K) (V : Opens X.carrier) (hV : Q.pt ∈ V) (s : X.presheaf.obj (op V)) :
    Q.app V hV s = algebraMap ℚ_[p] K (D.eval V Q.pt hV s : ℤ_[p]) := by
  rw [← Q.app_map V (openPoint Q.pt) rfl (openPoint_le hV), D.map_openPoint V Q.pt hV,
    Q.app_map ⊤ (openPoint Q.pt) rfl le_top, Q.app_σ]

/-- Evaluation at a point is a `K°`-point of the formal scheme. -/
def integralPoint (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] (x : X.carrier) :
    X.IntegralPoint p σ K where
  pt := x
  app V hV := (algebraMap ℚ_[p] K).comp (PadicInt.Coe.ringHom.comp (D.eval V x hV))
  continuous_app V hV := (continuous_algebraMap ℚ_[p] K).comp
    (continuous_subtype_val.comp (D.continuous_eval V x hV))
  norm_app_le V hV s := by
    simp only [RingHom.comp_apply, norm_algebraMap']
    exact PadicInt.norm_le_one _
  app_map U V hV i s := congrArg (fun z : ℤ_[p] => algebraMap ℚ_[p] K z) (D.eval_map i x hV s)
  isUnit_germ V hV s hs := by
    simp only [RingHom.comp_apply, norm_algebraMap'] at hs
    have hu : IsUnit ((X.presheaf.map (homOfLE (openPoint_le hV)).op).1 s) := by
      rw [D.map_openPoint V x hV s]
      exact ((PadicInt.isUnit_iff.2 hs).map σ).map _
    convert hu.map (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
      (openPoint x) x rfl).hom using 1
    exact (TopCat.Presheaf.germ_res_apply (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
      (homOfLE (openPoint_le hV)) x rfl s).symm
  app_σ a := congrArg (fun z : ℤ_[p] => algebraMap ℚ_[p] K z) (D.eval_σ x a)

end UnionOfPoints

/-- A `K`-point of a disjoint union of copies of `Sp ℚ_p` evaluates functions at its point. -/
theorem point_app {T : Type} [TopologicalSpace T] [DiscreteTopology T] {K : Type} [Field K]
    [Algebra ℚ_[p] K] (P : GRingedSpace.Point p (continuousGRingedSpace ℚ_[p] T) K) (U : Set T)
    (hU) (h : P.pt ∈ U) (g : C(U, ℚ_[p])) :
    P.app U hU h g = algebraMap ℚ_[p] K (g ⟨P.pt, h⟩) := by
  have hle : ({P.pt} : Set T) ≤ U := Set.singleton_subset_iff.2 h
  have e : ((continuousGRingedSpace ℚ_[p] T).presheaf.map (homOfLE hle).op).hom g =
      algebraMap ℚ_[p] C(({P.pt} : Set T), ℚ_[p]) (g ⟨P.pt, h⟩) := ContinuousMap.ext fun y => by
    obtain ⟨y, rfl⟩ := y
    exact (algebraMap_continuousMap_apply _ _).symm
  rw [← P.app_map U {P.pt} hU (isOpen_discrete _) rfl hle g]
  exact (congrArg (P.app {P.pt} (isOpen_discrete _) rfl) e).trans (AlgHom.commutes _ _)

/-- Evaluation at a point is a `K`-point of a disjoint union of copies of `Sp ℚ_p`. -/
def evalPoint {T : Type} [TopologicalSpace T] (K : Type) [Field K] [Algebra ℚ_[p] K] (x : T) :
    GRingedSpace.Point p (continuousGRingedSpace ℚ_[p] T) K where
  pt := x
  app U _ h := (Algebra.ofId ℚ_[p] K).comp
    (ContinuousMap.evalAlgHom ℚ_[p] ℚ_[p] (⟨x, h⟩ : U))
  app_map _ _ _ _ _ _ _ := rfl

/-- The specialisation map is a morphism. -/
theorem UnionOfPoints.isMorphism_sp {σ : ℤ_[p] →+* X.presheaf.obj (op ⊤)} (D : UnionOfPoints σ) :
    D.sp.IsMorphism where
  exists_continuous V := by
    refine ⟨(fun x : X.carrier => ({x} : Set X.carrier)) '' (V : Set X.carrier),
      ⟨V.isOpen, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact isOpen_discrete _
    · exact (Set.sUnion_image _ _).trans (Set.biUnion_of_singleton (V : Set X.carrier))
    · rintro _ ⟨x, hx, rfl⟩
      have hs : Function.Surjective (algebraMap ℚ_[p] C(({x} : Set X.carrier), ℚ_[p])) :=
        fun g => ⟨g ⟨x, rfl⟩, ContinuousMap.ext fun y => (algebraMap_continuousMap_apply _ _).trans
          (congrArg g (Subtype.ext (Set.mem_singleton_iff.1 y.2).symm))⟩
      obtain ⟨t, ht, hc⟩ := exists_affinoid_of_surjective hs
      refine ⟨Set.singleton_subset_iff.2 hx, t, ht, ?_⟩
      refine (congrArg (fun f : X.presheaf.obj (op V) → C(({x} : Set X.carrier), ℚ_[p]) =>
        Continuous f) (funext fun s => ?_)).mp
          (hc.comp (continuous_subtype_val.comp (D.continuous_eval V x hx)))
      refine ContinuousMap.ext fun y => ?_
      obtain ⟨y, rfl⟩ := y
      exact algebraMap_continuousMap_apply _ _
  exists_sends K _ _ _ P := ⟨D.integralPoint K P.pt, rfl, fun _ _ _ => point_app P _ _ _ _⟩

/-- Restriction of functions on a G-ringed space is transitive. -/
theorem map_map {S : GRingedSpace ℚ_[p]} {U V W : Set S.carrier} (i : V ≤ U) (j : W ≤ V)
    (s : S.presheaf.obj (op U)) :
    (S.presheaf.map (homOfLE j).op).hom ((S.presheaf.map (homOfLE i).op).hom s) =
      (S.presheaf.map (homOfLE (j.trans i)).op).hom s :=
  (congrArg (fun φ : S.presheaf.obj (op U) ⟶ S.presheaf.obj (op W) => φ.hom s)
    (S.presheaf.map_comp (homOfLE i).op (homOfLE j).op)).symm

section Glue

variable {σ : ℤ_[p] →+* X.presheaf.obj (op ⊤)} {S : GRingedSpace ℚ_[p]} (t : MapToFormal p S X σ)

omit [DiscreteTopology X.carrier] in
include t in
/-- A G-ringed space with a map to a formal scheme has no nonzero function on the empty set. -/
theorem subsingleton_of_eq_empty {W : Set S.carrier} (hW : W = ∅) :
    Subsingleton (S.presheaf.obj (op W)) := by
  subst hW
  have h := t.isAdmissibleCovering ∅
  have h' : S.gTopology.IsAdmissibleCovering (∅ : Set S.carrier) ∅ := by
    convert h using 1
    · simp
    · simp
  refine ⟨fun a b => ?_⟩
  obtain ⟨c, -, hc⟩ := S.isSheafFor h' (fun _ _ h => absurd h (Set.notMem_empty _))
    (fun _ _ _ _ _ _ _ h => absurd h (Set.notMem_empty _))
  exact (hc a fun _ _ h => absurd h (Set.notMem_empty _)).trans
    (hc b fun _ _ h => absurd h (Set.notMem_empty _)).symm

omit [DiscreteTopology X.carrier] in
/-- Constants at two points agree over a set that maps to both. -/
theorem algebraMap_eq_of_subset {U : Set X.carrier} (g : C(U, ℚ_[p])) {W : Set S.carrier} (x y : U)
    (hx : W ⊆ t.base ⁻¹' {x.1}) (hy : W ⊆ t.base ⁻¹' {y.1}) :
    algebraMap ℚ_[p] (S.presheaf.obj (op W)) (g x) = algebraMap ℚ_[p] _ (g y) := by
  rcases W.eq_empty_or_nonempty with hW | ⟨w, hw⟩
  · exact (subsingleton_of_eq_empty t hW).elim _ _
  · rw [Subtype.ext ((hx hw : t.base w = x.1).symm.trans (hy hw : t.base w = y.1))]

/-- Functions on the preimage of a set of points are given on the preimages of the points, and
constants glue. -/
theorem existsUnique_glue (U : Set X.carrier) (g : C(U, ℚ_[p])) :
    ∃! s : S.presheaf.obj (op (t.base ⁻¹' U)), ∀ x : U,
      (S.presheaf.map (homOfLE (Set.preimage_mono (f := t.base)
        (Set.singleton_subset_iff.2 x.2 : {x.1} ⊆ U))).op).hom s = algebraMap ℚ_[p] _ (g x) := by
  let 𝒰 : Set (Set S.carrier) := Set.range fun x : U => t.base ⁻¹' {x.1}
  have h𝒰 : S.gTopology.IsAdmissibleCovering (t.base ⁻¹' U) 𝒰 := by
    convert t.isAdmissibleCovering (Set.range fun x : U => openPoint x.1) using 1
    · congr 1
      ext x
      simp [openPoint]
    · rw [← Set.range_comp]
      rfl
  let F : Presieve.FamilyOfElements (S.presheaf ⋙ forget _)
      (fun V (_ : V ⟶ t.base ⁻¹' U) => V ∈ 𝒰) :=
    fun V _ hV => algebraMap ℚ_[p] (S.presheaf.obj (op V)) (g hV.choose)
  have hF : F.Compatible := by
    intro V W Z i j f f' hV hW _
    refine ((S.presheaf.map i.op).hom.commutes _).trans (Eq.trans ?_
      ((S.presheaf.map j.op).hom.commutes _).symm)
    exact algebraMap_eq_of_subset t g _ _ (i.le.trans hV.choose_spec.ge)
      (j.le.trans hW.choose_spec.ge)
  obtain ⟨s, hs, hu⟩ := S.isSheafFor h𝒰 F hF
  refine ⟨s, fun x => ?_, fun s' hs' => hu s' fun V f hV => ?_⟩
  · have hx : t.base ⁻¹' {x.1} ∈ 𝒰 := ⟨x, rfl⟩
    refine (hs (homOfLE (Set.preimage_mono (Set.singleton_subset_iff.2 x.2))) hx).trans ?_
    exact algebraMap_eq_of_subset t g _ _ hx.choose_spec.ge le_rfl
  · obtain ⟨x, rfl⟩ := id hV
    exact (hs' x).trans (algebraMap_eq_of_subset t g _ _ le_rfl hV.choose_spec.ge)

/-- The function on the preimage of `U` glued from constants on the preimages of the points. -/
def glue (U : Set X.carrier) (g : C(U, ℚ_[p])) : S.presheaf.obj (op (t.base ⁻¹' U)) :=
  (existsUnique_glue t U g).choose

/-- The glued function is `g x` over the point `x`. -/
theorem map_glue (U : Set X.carrier) (g : C(U, ℚ_[p])) (x : U) :
    (S.presheaf.map (homOfLE (Set.preimage_mono (f := t.base)
      (Set.singleton_subset_iff.2 x.2 : {x.1} ⊆ U))).op).hom (glue t U g) =
        algebraMap ℚ_[p] _ (g x) :=
  (existsUnique_glue t U g).choose_spec.1 x

/-- A function which is `g x` over each point `x` is the glued one. -/
theorem eq_glue {U : Set X.carrier} {g : C(U, ℚ_[p])} {s : S.presheaf.obj (op (t.base ⁻¹' U))}
    (h : ∀ x : U, (S.presheaf.map (homOfLE (Set.preimage_mono (f := t.base)
      (Set.singleton_subset_iff.2 x.2 : {x.1} ⊆ U))).op).hom s = algebraMap ℚ_[p] _ (g x)) :
    s = glue t U g :=
  (existsUnique_glue t U g).choose_spec.2 s h

/-- Gluing is a map of algebras. -/
def glueHom (U : Set X.carrier) : C(U, ℚ_[p]) →ₐ[ℚ_[p]] S.presheaf.obj (op (t.base ⁻¹' U)) where
  toFun g := glue t U g
  map_one' := (eq_glue t fun x => (map_one _).trans (map_one _).symm).symm
  map_mul' g h := (eq_glue t fun x => by
    rw [map_mul, map_glue, map_glue, ContinuousMap.mul_apply, map_mul]).symm
  map_zero' := (eq_glue t fun x => (map_zero _).trans (map_zero _).symm).symm
  map_add' g h := (eq_glue t fun x => by
    rw [map_add, map_glue, map_glue, ContinuousMap.add_apply, map_add]).symm
  commutes' c := (eq_glue t fun x => by
    rw [AlgHom.commutes, algebraMap_continuousMap_apply]).symm

/-- The preimages of an open covering of a discrete formal scheme are an admissible covering. -/
theorem isAdmissibleCovering_preimage {U : Set X.carrier} {𝒰 : Set (Set X.carrier)}
    (h : ⋃₀ 𝒰 = U) :
    S.gTopology.IsAdmissibleCovering (t.base ⁻¹' U) (Set.preimage t.base '' 𝒰) := by
  convert t.isAdmissibleCovering {V | (V : Set X.carrier) ∈ 𝒰} using 1
  · rw [← h]
    refine congrArg (t.base ⁻¹' ·) (Set.ext fun x => ?_)
    simp only [Set.mem_sUnion, Opens.coe_sSup, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨V, hV, hx⟩ => ⟨⟨V, isOpen_discrete V⟩, hV, hx⟩, fun ⟨V, hV, hx⟩ => ⟨V, hV, hx⟩⟩
  · exact Set.ext fun W => ⟨fun ⟨V, hV, e⟩ => ⟨⟨V, isOpen_discrete V⟩, hV, e⟩,
      fun ⟨V, hV, e⟩ => ⟨V, hV, e⟩⟩

/-- Gluing is compatible with restriction. -/
theorem glueHom_restrict {U V : Set X.carrier} (i : V ≤ U) (g : C(U, ℚ_[p])) :
    glueHom t V (g.comp ⟨Set.inclusion i, continuous_inclusion i⟩) =
      (S.presheaf.map (homOfLE (Set.preimage_mono (f := t.base) i)).op).hom (glueHom t U g) := by
  refine (eq_glue t fun x => ?_).symm
  exact (map_map _ _ _).trans (map_glue t U g ⟨x.1, i x.2⟩)

/-- The factorisation of a map to a disjoint union of copies of `Spf ℤ_p` through the disjoint union
of copies of `Sp ℚ_p`. -/
def lift : GRingedSpaceHom S (continuousGRingedSpace ℚ_[p] X.carrier) where
  base := t.base
  isAdmissibleOpen {U} hU := t.isAdmissibleOpen ⟨U, hU⟩
  isAdmissibleCovering h := isAdmissibleCovering_preimage t h.2.2
  app U _ := glueHom t U
  app_map _ _ i g := glueHom_restrict t i g

variable (D : UnionOfPoints σ)

/-- It is a factorisation. -/
theorem isComp_lift : D.sp.IsComp (lift t) t := by
  refine ⟨fun _ => rfl, fun V s => (eq_glue t fun x => ?_).symm⟩
  refine (map_map _ _ _).trans ((t.app_map (UnionOfPoints.openPoint_le x.2) s).symm.trans ?_)
  rw [D.map_openPoint V x.1 x.2 s]
  refine (t.app_map le_top _).trans ?_
  rw [t.app_σ]
  exact AlgHom.commutes _ _

/-- It is the only one. -/
theorem eq_lift (u : GRingedSpaceHom S (continuousGRingedSpace ℚ_[p] X.carrier))
    (hu : D.sp.IsComp u t) : u = lift t := by
  obtain ⟨h, -⟩ := hu
  obtain ⟨b, h1, h2, a, h3⟩ := u
  obtain rfl : b = t.base := funext h
  have : a = fun U _ => glueHom t U := funext fun (U : Set X.carrier) => funext fun hU =>
      AlgHom.ext fun (g : C(U, ℚ_[p])) => by
    refine eq_glue t fun x => ?_
    have hx : ({x.1} : Set X.carrier) ≤ U := Set.singleton_subset_iff.2 x.2
    refine (h3 hU (isOpen_discrete _) hx g).symm.trans ?_
    have e : ((continuousGRingedSpace ℚ_[p] X.carrier).presheaf.map (homOfLE hx).op).hom g =
        algebraMap ℚ_[p] C(({x.1} : Set X.carrier), ℚ_[p]) (g x) := ContinuousMap.ext fun y =>
      (congrArg g (Subtype.ext (Set.mem_singleton_iff.1 y.2))).trans
        (algebraMap_continuousMap_apply _ _).symm
    exact (congrArg _ e).trans (AlgHom.commutes _ _)
  subst this
  rfl

end Glue

/-- Two `K`-points of a disjoint union of copies of `Sp ℚ_p` over the same point agree. -/
theorem point_ext {T : Type} [TopologicalSpace T] [DiscreteTopology T] {K : Type} [Field K]
    [Algebra ℚ_[p] K] {P Q : GRingedSpace.Point p (continuousGRingedSpace ℚ_[p] T) K}
    (h : P.pt = Q.pt) : P = Q := by
  have hP := point_app P
  have hQ := point_app Q
  rcases P with ⟨x, a, h1⟩
  rcases Q with ⟨y, b, h2⟩
  obtain rfl : x = y := h
  obtain rfl : a = b := funext fun U => funext fun hU => funext fun hx => AlgHom.ext fun g =>
    (hP U hU hx g).trans (hQ U hU hx g).symm
  rfl

/-- Berthelot's generic fibre of a disjoint union `X` of copies of `Spf ℤ_p` is the disjoint union
of as many copies of `Sp ℚ_p`. -/
def UnionOfPoints.genericFiber {σ : ℤ_[p] →+* X.presheaf.obj (op ⊤)} (D : UnionOfPoints σ)
    (hσ : Continuous σ) (hX : X.IsLocallyFormallyOfFiniteType p)
    (hr : (continuousGRingedSpace ℚ_[p] X.carrier).IsRigidAnalytic) : X.GenericFiber p σ hσ hX where
  toGRingedSpace := continuousGRingedSpace ℚ_[p] X.carrier
  isRigidAnalytic := hr
  sp := D.sp
  isMorphism_sp := D.isMorphism_sp
  existsUnique_hom S _ t _ := ⟨lift t, isComp_lift t D, fun u hu => eq_lift t D u hu⟩
  existsUnique_point K _ _ _ Q := by
    refine ⟨evalPoint K Q.pt, ⟨rfl, fun V hV s => (D.integralPoint_app Q V hV s).symm⟩,
      fun P hP => point_ext hP.1⟩

end DiscretePoints

variable (p)

/-- The space of `Spf ℤ_p ⊔ Spf ℤ_p` is discrete. -/
theorem discreteTopology_two : DiscreteTopology (twoFormalScheme p).carrier :=
  inferInstanceAs (DiscreteTopology Bool)

/-- The space of `Spf ℤ_p` is discrete. -/
theorem discreteTopology_spf : DiscreteTopology (spfFormalScheme p).carrier := by
  have : Subsingleton (FormalSpectrum ℤ_[p]) :=
    ⟨fun x y => (eq_closedPt p x).trans (eq_closedPt p y).symm⟩
  exact inferInstanceAs (DiscreteTopology (FormalSpectrum ℤ_[p]))

attribute [local instance] discreteTopology_two discreteTopology_spf

/-- `Spf ℤ_p ⊔ Spf ℤ_p` is a disjoint union of copies of `Spf ℤ_p`. -/
def twoUnion : UnionOfPoints (sigmaTwo p) where
  val b := Pi.evalRingHom (fun _ : ({b} : Set Bool) => ℤ_[p]) ⟨b, rfl⟩
  continuous_val b := continuous_apply _
  map_σ_val b s := funext fun y => by
    obtain ⟨y, rfl⟩ := y
    rfl
  val_map_σ _ _ := rfl

/-- `Spf ℤ_p` is one copy of `Spf ℤ_p`. -/
def spfUnion : UnionOfPoints (sigma p) where
  val x := (objIso p (openPoint x) (eq_closedPt p x).symm).hom.1
  continuous_val x := (objIso p (openPoint x) (eq_closedPt p x).symm).hom.2
  map_σ_val x s := (map_objIso_inv p le_top (eq_closedPt p x).symm _).trans
    (objIso_inv_hom p (openPoint x) (eq_closedPt p x).symm s)
  val_map_σ x a := (congrArg (objIso p (openPoint x) (eq_closedPt p x).symm).hom.1
    (map_objIso_inv p le_top (eq_closedPt p x).symm a)).trans
      (objIso_hom_inv p (openPoint x) (eq_closedPt p x).symm a)

/-- Berthelot's generic fibre of `Spf ℤ_p` is `Sp ℚ_p`. -/
def spfGenericFiber : (spfFormalScheme p).GenericFiber p (sigma p) (continuous_sigma p)
    (isLocallyFormallyOfFiniteType p) :=
  (spfUnion p).genericFiber _ _ (continuousGRingedSpace_isRigidAnalytic _ _)

/-- Berthelot's generic fibre of `Spf ℤ_p ⊔ Spf ℤ_p` is `Sp ℚ_p ⊔ Sp ℚ_p`. -/
def twoGenericFiber : (twoFormalScheme p).GenericFiber p (sigmaTwo p) (continuous_sigmaTwo p)
    (isLocallyFormallyOfFiniteType_two p) :=
  (twoUnion p).genericFiber _ _ (continuousGRingedSpace_isRigidAnalytic _ _)

section Unique

variable {p} {X : FormalScheme.{0}} {σ : ℤ_[p] →+* X.presheaf.obj (op ⊤)} {hσ : Continuous σ}
  {hX : X.IsLocallyFormallyOfFiniteType p} {S Y Z : GRingedSpace ℚ_[p]}

/-- A `K`-point goes to one `K°`-point. -/
theorem sends_unique {t : MapToFormal p S X σ} {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K]
    {P : S.Point p K} {Q Q' : X.IntegralPoint p σ K} (h : t.Sends P Q) (h' : t.Sends P Q') :
    Q = Q' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  rcases Q with ⟨x, a, h1, h2, h3, h4, h5⟩
  rcases Q' with ⟨y, b, h1', h2', h3', h4', h5'⟩
  obtain rfl : x = y := e.symm.trans e'
  obtain rfl : a = b := funext fun U => funext fun hU => RingHom.ext fun s =>
    (h U hU s).symm.trans (h' U hU s)
  rfl

/-- `X_η(K) ≃ X(K°)` for finite `K/ℚ_p`. -/
def pointEquiv (G : X.GenericFiber p σ hσ hX) (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] : G.toGRingedSpace.Point p K ≃ X.IntegralPoint p σ K where
  toFun P := (G.isMorphism_sp.exists_sends K P).choose
  invFun Q := (G.existsUnique_point K Q).choose
  left_inv P := ((G.existsUnique_point K _).choose_spec.2 P
    (G.isMorphism_sp.exists_sends K P).choose_spec).symm
  right_inv Q := sends_unique (G.isMorphism_sp.exists_sends K _).choose_spec
    (G.existsUnique_point K Q).choose_spec.1

/-- The identity of a G-ringed space. -/
def homId (S : GRingedSpace ℚ_[p]) : GRingedSpaceHom S S where
  base := id
  isAdmissibleOpen h := h
  isAdmissibleCovering {U 𝒰} h := by
    change S.gTopology.IsAdmissibleCovering U (id '' 𝒰)
    rwa [Set.image_id]
  app _ _ := AlgHom.id _ _
  app_map _ _ _ _ := rfl

/-- The composite of two morphisms of G-ringed spaces. -/
def homComp (u : GRingedSpaceHom S Y) (v : GRingedSpaceHom Y Z) : GRingedSpaceHom S Z where
  base := v.base ∘ u.base
  isAdmissibleOpen h := u.isAdmissibleOpen (v.isAdmissibleOpen h)
  isAdmissibleCovering h := by
    have := u.isAdmissibleCovering (v.isAdmissibleCovering h)
    rwa [← Set.image_comp] at this
  app U hU := (u.app _ (v.isAdmissibleOpen hU)).comp (v.app U hU)
  app_map hU hV i s := (congrArg (u.app _ _) (v.app_map hU hV i s)).trans
    (u.app_map (v.isAdmissibleOpen hU) (v.isAdmissibleOpen hV) (Set.preimage_mono i) _)

/-- A map to `X` is its composite with the identity. -/
theorem isComp_homId (t : MapToFormal p S X σ) : t.IsComp (homId S) t :=
  ⟨fun _ => rfl, fun V s => (congrArg (fun φ : S.presheaf.obj (op (t.base ⁻¹' V)) ⟶ _ => φ.hom
    (t.app V s)) (S.presheaf.map_id (op (t.base ⁻¹' V)))).symm⟩

/-- Composites with a map to `X` compose. -/
theorem isComp_homComp {r : MapToFormal p Z X σ} {t : MapToFormal p Y X σ}
    {t' : MapToFormal p S X σ} {v : GRingedSpaceHom Y Z} {u : GRingedSpaceHom S Y}
    (h : r.IsComp v t) (h' : t.IsComp u t') : r.IsComp (homComp u v) t' := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨h', hh'⟩ := h'
  refine ⟨fun x => (h (u.base x)).trans (h' x), fun V s => ?_⟩
  have hle : v.base ⁻¹' (r.base ⁻¹' V) ≤ t.base ⁻¹' V := fun x hx =>
    show t.base x ∈ V from h x ▸ hx
  refine (congrArg (u.app _ (v.isAdmissibleOpen (r.isAdmissibleOpen V))) (hh V s)).trans ?_
  refine (u.app_map (t.isAdmissibleOpen V) _ hle _).trans ?_
  exact (congrArg _ (hh' V s)).trans (map_map _ _ _)

/-- The generic fibre of a formal scheme is unique up to isomorphism: two of them have inverse
morphisms between them. -/
theorem exists_inverse (G H : X.GenericFiber p σ hσ hX) :
    ∃ (u : GRingedSpaceHom G.toGRingedSpace H.toGRingedSpace)
      (v : GRingedSpaceHom H.toGRingedSpace G.toGRingedSpace),
      homComp u v = homId _ ∧ homComp v u = homId _ := by
  obtain ⟨u, hu, -⟩ := H.existsUnique_hom _ G.isRigidAnalytic G.sp G.isMorphism_sp
  obtain ⟨v, hv, -⟩ := G.existsUnique_hom _ H.isRigidAnalytic H.sp H.isMorphism_sp
  exact ⟨u, v, (G.existsUnique_hom _ G.isRigidAnalytic G.sp G.isMorphism_sp).unique
    (isComp_homComp hv hu) (isComp_homId _),
    (H.existsUnique_hom _ H.isRigidAnalytic H.sp H.isMorphism_sp).unique
    (isComp_homComp hu hv) (isComp_homId _)⟩

/-- An endomorphism that is the identity is the identity on global functions. -/
theorem app_univ_of_eq_homId {w : GRingedSpaceHom S S} (h : w = homId S) (hU)
    (s : S.presheaf.obj (op Set.univ)) : w.app Set.univ hU s = s := by
  subst h
  rfl

/-- The functions on the generic fibre are determined by the formal scheme. -/
theorem nonempty_algEquiv_genericFiber (G H : X.GenericFiber p σ hσ hX) :
    Nonempty (G.toGRingedSpace.presheaf.obj (op Set.univ) ≃ₐ[ℚ_[p]]
      H.toGRingedSpace.presheaf.obj (op Set.univ)) := by
  obtain ⟨u, v, h, h'⟩ := exists_inverse G H
  exact ⟨AlgEquiv.ofAlgHom (v.app Set.univ G.isRigidAnalytic.1.isAdmissibleOpen_univ)
    (u.app Set.univ H.isRigidAnalytic.1.isAdmissibleOpen_univ)
    (AlgHom.ext fun s => app_univ_of_eq_homId h' H.isRigidAnalytic.1.isAdmissibleOpen_univ s)
    (AlgHom.ext fun s => app_univ_of_eq_homId h G.isRigidAnalytic.1.isAdmissibleOpen_univ s)⟩

end Unique

/-- The functions on a generic fibre of `Spf ℤ_p` are the constants: it is a reduced point. -/
theorem surjective_algebraMap_genericFiber_spf (G : (spfFormalScheme p).GenericFiber p (sigma p)
    (continuous_sigma p) (isLocallyFormallyOfFiniteType p)) :
    Function.Surjective (algebraMap ℚ_[p] (G.toGRingedSpace.presheaf.obj (op Set.univ))) := by
  obtain ⟨u, v, h, -⟩ := exists_inverse G (spfGenericFiber p)
  intro s
  let g : C((Set.univ : Set (FormalSpectrum ℤ_[p])), ℚ_[p]) :=
    v.app Set.univ G.isRigidAnalytic.1.isAdmissibleOpen_univ s
  refine ⟨g ⟨closedPt p, trivial⟩, ?_⟩
  have hg : algebraMap ℚ_[p] C((Set.univ : Set (FormalSpectrum ℤ_[p])), ℚ_[p])
      (g ⟨closedPt p, trivial⟩) = g := ContinuousMap.ext fun y =>
    (algebraMap_continuousMap_apply _ _).trans (congrArg g (Subtype.ext (eq_closedPt p y.1).symm))
  refine ((u.app Set.univ isOpen_univ).commutes _).symm.trans ((congrArg _ hg).trans ?_)
  exact app_univ_of_eq_homId h G.isRigidAnalytic.1.isAdmissibleOpen_univ s

/-- Every generic fibre of `Spf ℤ_p` has exactly one `K`-point, for every finite `K/ℚ_p`. -/
theorem nonempty_unique_point_genericFiber (G : (spfFormalScheme p).GenericFiber p (sigma p)
    (continuous_sigma p) (isLocallyFormallyOfFiniteType p)) (K : Type) [NormedField K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    Nonempty (Unique (G.toGRingedSpace.Point p K)) :=
  haveI := uniqueOfSubsingleton (integralPoint p K)
  ⟨(pointEquiv G K).unique⟩

/-- Degenerate case: every generic fibre of the empty formal scheme has no `K`-point. -/
theorem isEmpty_point_genericFiber_empty (G : emptyFormalScheme.GenericFiber p (sigmaEmpty p)
    (continuous_sigmaEmpty p) (isLocallyFormallyOfFiniteType_empty p)) (K : Type) [NormedField K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    IsEmpty (G.toGRingedSpace.Point p K) :=
  ⟨fun y => isEmptyElim (pointEquiv G K y).pt⟩

/-- `Spf ℤ_p ⊔ Spf ℤ_p` has a generic fibre: `Sp ℚ_p ⊔ Sp ℚ_p`. -/
theorem nonempty_genericFiber_two : Nonempty ((twoFormalScheme p).GenericFiber p (sigmaTwo p)
    (continuous_sigmaTwo p) (isLocallyFormallyOfFiniteType_two p)) :=
  ⟨twoGenericFiber p⟩

/-- The thickened point `Sp ℚ_p[ε]` is no generic fibre of `Spf ℤ_p`, though it has one `K`-point
for every finite `K/ℚ_p`. -/
theorem genericFiber_spf_ne_thickenedPoint (G : (spfFormalScheme p).GenericFiber p (sigma p)
    (continuous_sigma p) (isLocallyFormallyOfFiniteType p)) :
    G.toGRingedSpace ≠ thickenedPoint ℚ_[p] := fun h =>
  not_surjective_algebraMap_thickenedPoint ℚ_[p]
    (h ▸ surjective_algebraMap_genericFiber_spf p G)

end GenericFibre

/-- `b ↦ ¬b` on the two points. -/
def notIso : twoPt ≅ twoPt :=
  TopCat.isoOfHomeo
    { toFun := not
      invFun := not
      left_inv := Bool.not_not
      right_inv := Bool.not_not
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- `𝒪(¬U) ≅ 𝒪(U)`, precomposition with `¬`. -/
def swapNatIso : (notIso).hom _* (twoSheafedSpace p).presheaf ≅ (twoSheafedSpace p).presheaf :=
  NatIso.ofComponents (fun W =>
    { hom := ⟨RingHom.pi fun w : (W.unop : Set Bool) =>
          Pi.evalRingHom _ ⟨!w.1, show (!(!w.1)) ∈ (W.unop : Set Bool) by
            rw [Bool.not_not]; exact w.2⟩,
        continuous_pi fun _ => continuous_apply _⟩
      inv := ⟨RingHom.pi fun v => Pi.evalRingHom _ ⟨!v.1, v.2⟩,
        continuous_pi fun _ => continuous_apply _⟩
      hom_inv_id := Subtype.ext (RingHom.ext fun s => funext fun v =>
        congrArg s (Subtype.ext (Bool.not_not v.1)))
      inv_hom_id := Subtype.ext (RingHom.ext fun s => funext fun v =>
        congrArg s (Subtype.ext (Bool.not_not v.1))) })
    fun _ => rfl

/-- The swap `Spf ℤ_p ⊔ Spf ℤ_p → Spf ℤ_p ⊔ Spf ℤ_p` of the two components, an automorphism: its
stalk maps are isomorphisms, hence local. -/
def swapHom : (twoFormalScheme p) ⟶ (twoFormalScheme p) :=
  ⟨(PresheafedSpace.isoOfComponents notIso (swapNatIso p)).hom, fun _ => isLocalHom_of_isIso _⟩

/-- The swap is not the identity: it exchanges the two points. -/
theorem swapHom_base (b : Bool) : (swapHom p).hom.base b = !b := rfl

/-- `Spf ℤ₂` as a topologically ringed space: the skyscraper sheaf `ℤ₂` at `(2)`, with
`𝒪(D(f)) ≅ ℤ₂[1/f]^`. -/
def structureSheaf_two : FormalSpectrum.StructureSheaf ℤ_[2] (idealP 2) (isAdic_span_p 2) :=
    structureSheaf 2

/-- The affine chart `Spf ℤ₂` of `Spf ℤ₂` (`U = ⊤`, `I = (2)`). -/
def affineChart_two : FormalScheme.AffineChart (structureSheaf 2).toSheafedSpace := spfChart 2

/-- The formal scheme `Spf ℤ₂`. -/
def formalScheme_two : FormalScheme.{0} := spfFormalScheme 2

/-- The swap of the two components of `Spf ℤ₂ ⊔ Spf ℤ₂` (`Spf(ℤ₂ × ℤ₂)`): a morphism of formal
schemes that is not the identity (`swapHom_base`). -/
def hom_two : FormalScheme.Hom (twoFormalScheme 2) (twoFormalScheme 2) := swapHom 2

/-- A `ℤ₂`-point of the two-point formal scheme `Spf ℤ₂ ⊔ Spf ℤ₂` over `ℤ₂` (`K = ℚ₂`), at the
second point; `X(ℤ₂)` has two elements (`twoIntegralPointEquiv`). -/
def integralPoint_two : (twoFormalScheme 2).IntegralPoint 2 (sigmaTwo 2) ℚ_[2] :=
  twoIntegralPoint 2 ℚ_[2] true

/-- A `ℚ₂`-point of the two-point rigid space `Sp ℚ₂ ⊔ Sp ℚ₂` (`Sp(ℚ₂ × ℚ₂)`), at the second
point; `X_η(ℚ₂)` has two elements (`spTwoPointEquiv`). -/
def point_two : GRingedSpace.Point 2 (spTwo 2) ℚ_[2] := spTwoPoint 2 ℚ_[2] true

/-- Berthelot's generic fibre `(Spf ℤ₂ ⊔ Spf ℤ₂)_η = Sp ℚ₂ ⊔ Sp ℚ₂`. -/
def genericFiber_two : (twoFormalScheme 2).GenericFiber 2 (sigmaTwo 2) (continuous_sigmaTwo 2)
    (isLocallyFormallyOfFiniteType_two 2) :=
  twoGenericFiber 2

section Discrete

/-- Every function on the preimage of a chart `Spf A` with discrete `A` comes from `A`, where `f` is
the map of the adic spectrum of `A`. -/
theorem exists_chartGerm_eq {X : SheafedSpace.{u + 1, u, u} TopCommRingCat.{u}}
    (c : FormalScheme.AffineChart X) [DiscreteTopology c.A] {Y : ValuedRingedSpace.{u}}
    (f : Y.toPresheafedSpace ⟶ X.toPresheafedSpace) (P : HuberPair c.A)
    (h : IsAdicSpectrumOver c f P) (s : Y.presheaf.obj (op ((Opens.map f.base).obj c.U))) :
    ∃ a : c.A, ∀ y : (Opens.map f.base).obj c.U, TopCat.Presheaf.germ
      (Y.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) _ y.1 y.2 s = chartGerm c f y a := by
  obtain ⟨e, he⟩ := h
  have := PresheafedSpace.c_isIso_of_iso e.hom
  let W : Opens Y.carrier := ((Opens.map f.base).obj c.U).isOpenEmbedding.functor.obj
    ((Opens.map e.hom.base).obj ⊤)
  have hW : W ≤ (Opens.map f.base).obj c.U := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  obtain ⟨t, ht⟩ : ∃ t, (e.hom.c.app (op ⊤)).1 t = (Y.presheaf.map (homOfLE hW).op).1 s :=
    ⟨(inv (e.hom.c.app (op ⊤))).1 ((Y.presheaf.map (homOfLE hW).op).1 s),
      congrArg (fun φ : Y.presheaf.obj (op W) ⟶ Y.presheaf.obj (op W) =>
        φ.1 ((Y.presheaf.map (homOfLE hW).op).1 s)) (IsIso.inv_hom_id (e.hom.c.app (op ⊤)))⟩
  obtain ⟨a, rfl⟩ := surjective_toStructureSections P (W := ((⊤ : Opens (TopCat.of (Spa P))) :
    Set (Spa P))) rfl t
  refine ⟨a, fun y => Eq.trans ?_ ((he y).2.1 a)⟩
  rw [ht]
  exact (TopCat.Presheaf.germ_res_apply (Y.presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
    (homOfLE hW) y.1 ⟨y, trivial, rfl⟩ s).symm

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- On a Huber pair `(A, A)` the elements `a` with `|a(v)| < 1` form a prime ideal. -/
def smallIdeal (P : HuberPair A) (hP : P.plus = ⊤) (v : Spa P) : PrimeSpectrum A :=
  letI := v.1
  have hle (a : A) : ValuativeRel.valuation A a ≤ 1 := by
    have h := (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation A) a 1).1
      (v.2.2 a (hP ▸ Subring.mem_top a))
    rwa [map_one] at h
  have hlt (a : A) : ¬ v.1.vle 1 a ↔ ValuativeRel.valuation A a < 1 := by
    rw [← not_le, ← map_one (ValuativeRel.valuation A)]
    exact not_congr (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation A) 1 a)
  { asIdeal :=
      { carrier := {a | ¬ v.1.vle 1 a}
        add_mem' := fun {a b} ha hb => (hlt _).2 (((ValuativeRel.valuation A).map_add a b).trans_lt
          (max_lt ((hlt a).1 ha) ((hlt b).1 hb)))
        zero_mem' := (hlt 0).2 (by rw [map_zero]; exact zero_lt_one)
        smul_mem' := fun c {a} ha => (hlt _).2 (by
          rw [smul_eq_mul, map_mul]
          exact (mul_le_of_le_one_left' (hle c)).trans_lt ((hlt a).1 ha)) }
    isPrime := by
      refine Ideal.isPrime_iff.2 ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} h => ?_⟩
      · have := (hlt 1).1 h
        rw [map_one] at this
        exact lt_irrefl _ this
      · by_contra hab
        rw [not_or] at hab
        have ha := (hle a).antisymm (not_lt.1 fun h' => hab.1 ((hlt a).2 h'))
        have hb := (hle b).antisymm (not_lt.1 fun h' => hab.2 ((hlt b).2 h'))
        have := (hlt (a * b)).1 h
        rw [map_mul, ha, hb, one_mul] at this
        exact lt_irrefl _ this }

variable [DiscreteTopology A] (P : HuberPair A) (hP : P.plus = ⊤)

/-- The points of `Spa(A, A)` over `D(f)` are those with `|f(v)| ≥ 1`. -/
theorem notMem_smallIdeal_iff (v : Spa P) (f : A) : f ∉ (smallIdeal P hP v).asIdeal ↔
    v ∈ Spa.rationalOpen P (unitPresentation f).T (unitPresentation f).s := by
  change ¬ ¬ v.1.vle 1 f ↔ (∀ t ∈ ({1} : Finset A), v.1.vle t f) ∧ ¬ v.1.vle f 0
  rw [not_not]
  simp only [Finset.mem_singleton, forall_eq]
  exact ⟨fun h => ⟨h, fun h0 => v.1.not_vle_one_zero (v.1.vle_trans h h0)⟩, fun h => h.1⟩

/-- The specialisation map `Spa(A, A) → Spf A`, `v ↦ {a | |a(v)| < 1}`, for a discrete ring. -/
def specialize : TopCat.of (Spa P) ⟶ TopCat.of (FormalSpectrum A) :=
  TopCat.ofHom
    { toFun := fun v => ⟨smallIdeal P hP v, isOpen_discrete _⟩
      continuous_toFun := (PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.2 (by
        rintro _ ⟨f, rfl⟩
        convert Spa.DiscreteRing.isOpen_rationalOpen P (unitPresentation f).T
          (unitPresentation f).s using 1
        exact Set.ext fun v => notMem_smallIdeal_iff P hP v f)).subtype_mk _ }

/-- The preimage of `D(f)` in `Spa(A, A)` is the rational subset `{|f(v)| ≥ 1}`. -/
theorem rationalOpen_eq (f : A) : Spa.rationalOpen P (unitPresentation f).T (unitPresentation f).s =
    ((Opens.map (specialize P hP)).obj (FormalSpectrum.basicOpen f) : Set (Spa P)) :=
  Set.ext fun v => (notMem_smallIdeal_iff P hP v f).symm

/-- The discrete topology is the one of the powers of the zero ideal. -/
theorem isAdic_bot : IsAdic (⊥ : Ideal A) :=
  isAdic_iff.2 ⟨fun _ => isOpen_discrete _, fun s hs => ⟨1, by
    simpa only [pow_one, Submodule.bot_coe, Set.singleton_subset_iff] using mem_of_mem_nhds hs⟩⟩

omit [TopologicalSpace A] [DiscreteTopology A] in
/-- `A[1/f]` with the topology of the powers of the zero ideal is discrete. -/
theorem discreteTopology_adicAway_bot (f : A) :
    letI := FormalSpectrum.adicAway (⊥ : Ideal A) f
    DiscreteTopology (Localization.Away f) := by
  let := FormalSpectrum.adicAway (⊥ : Ideal A) f
  have h := (Ideal.hasBasis_nhds_zero_adic (WithIdeal.i : Ideal (Localization.Away f))).mem_of_mem
    (i := 1) trivial
  have h0 : (((WithIdeal.i : Ideal (Localization.Away f)) ^ 1 : Ideal (Localization.Away f)) :
      Set (Localization.Away f)) = {0} := by
    rw [pow_one, show (WithIdeal.i : Ideal (Localization.Away f)) = ⊥ from Ideal.map_bot]
    rfl
  rw [h0] at h
  exact discreteTopology_of_isOpen_singleton_zero (isOpen_iff_mem_nhds.2 fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]
    exact h)

/-- `A⟨1/f⟩`, the completion of the discrete ring `A[1/f]`, is the completion of `A[1/f]` for the
zero ideal. -/
def completedIso (f : A) : TopCommRingCat.of (unitPresentation f).CompletedRing ≅
    FormalSpectrum.completedAway (⊥ : Ideal A) f :=
  letI := FormalSpectrum.adicAway (⊥ : Ideal A) f
  haveI := discreteTopology_adicAway_bot f
  let i : (unitPresentation f).AwayRing →+* Localization.Away f := RingHom.id _
  let j : Localization.Away f →+* (unitPresentation f).AwayRing := RingHom.id _
  have hi : UniformContinuous i :=
    uniformContinuous_addMonoidHom_of_continuous continuous_of_discreteTopology
  have hj : UniformContinuous j :=
    uniformContinuous_addMonoidHom_of_continuous continuous_of_discreteTopology
  { hom := ⟨UniformSpace.Completion.mapRingHom i continuous_of_discreteTopology,
      UniformSpace.Completion.continuous_map⟩
    inv := ⟨UniformSpace.Completion.mapRingHom j continuous_of_discreteTopology,
      UniformSpace.Completion.continuous_map⟩
    hom_inv_id := Subtype.ext (RingHom.ext fun x => congrFun
      ((UniformSpace.Completion.map_comp hj hi).trans UniformSpace.Completion.map_id) x)
    inv_hom_id := Subtype.ext (RingHom.ext fun x => congrFun
      ((UniformSpace.Completion.map_comp hi hj).trans UniformSpace.Completion.map_id) x) }

/-- `completedIso` is an isomorphism under `A`. -/
theorem completedIso_toCompletedRing (f a : A) :
    (completedIso f).hom.1 ((unitPresentation f).toCompletedRing a) =
      FormalSpectrum.toCompletedAway (⊥ : Ideal A) f a := by
  let := FormalSpectrum.adicAway (⊥ : Ideal A) f
  have := discreteTopology_adicAway_bot f
  let i : (unitPresentation f).AwayRing →+* Localization.Away f := RingHom.id (Localization.Away f)
  have hi : UniformContinuous i :=
    uniformContinuous_addMonoidHom_of_continuous continuous_of_discreteTopology
  exact UniformSpace.Completion.map_coe hi (algebraMap A (unitPresentation f).AwayRing a)

/-- The sections of the structure sheaf of `Spa(A, A)` over `{|f(v)| ≥ 1}` are `A⟨1/f⟩`. -/
def componentIso (f : A) : TopCommRingCat.of (Spa.structureSections P
      ((Opens.map (specialize P hP)).obj (FormalSpectrum.basicOpen f) : Set (Spa P))) ≅
    TopCommRingCat.of (unitPresentation f).CompletedRing :=
  let e := RingEquiv.ofBijective _ (bijective_componentAt P (unitPresentation f)
    (rationalOpen_eq P hP f))
  { hom := ⟨e, continuous_componentAt P _ _⟩
    inv := ⟨e.symm, continuous_of_discreteTopology⟩
    hom_inv_id := Subtype.ext (RingHom.ext e.symm_apply_apply)
    inv_hom_id := Subtype.ext (RingHom.ext e.apply_symm_apply) }

/-- The structure sheaf of `Spf A`, `A` a discrete ring: the functions of `Spa(A, A)` on the
preimages of the opens. -/
def discreteStructureSheaf (h : P.IsSheafy) :
    FormalSpectrum.StructureSheaf A ⊥ isAdic_bot where
  sheaf := ⟨specialize P hP _* Spa.structurePresheaf P,
    TopCat.Sheaf.pushforward_sheaf_of_sheaf _ h⟩
  toΓ := Spa.toStructureSections P _
  basicOpenIso f := componentIso P hP f ≪≫ completedIso f
  basicOpenIso_toΓ f := RingHom.ext fun a => completedIso_toCompletedRing f a

/-- The chart `Spf A` of `Spf A` itself. -/
def discreteChart (h : P.IsSheafy) :
    FormalScheme.AffineChart (discreteStructureSheaf P hP h).toSheafedSpace where
  U := ⊤
  A := A
  I := ⊥
  isAdic := isAdic_bot
  fg := Submodule.fg_bot
  S := discreteStructureSheaf P hP h
  iso := SheafedSpace.restrictTopIso _

/-- The specialisation map `Spa(A, A) → Spf A` of topologically ringed spaces. -/
def discreteToSpf (h : P.IsSheafy) : (Spa.valuedSpace P h).toPresheafedSpace ⟶
    (discreteStructureSheaf P hP h).toSheafedSpace.toPresheafedSpace :=
  ⟨specialize P hP, 𝟙 _⟩

omit [DiscreteTopology A] in
/-- The germ at a point of `Spa(A, A)` of an element of `A` over any open. -/
theorem germ_toStructureSections (y : Spa P) (W : Opens (TopCat.of (Spa P))) (hW : y ∈ W) (a : A) :
    StalkValuation.germ W y hW (Spa.toStructureSections P W.1 a) =
      StalkValuation.germ ⊤ y trivial (Spa.toStructureSections P _ a) :=
  TopCat.Presheaf.germ_res_apply
    (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat) (homOfLE le_top) _ hW
    (Spa.toStructureSections P ((⊤ : Opens (TopCat.of (Spa P))) : Set (Spa P)) a)

/-- The adic space of `Spf A`, `A` a discrete ring, is `Spa(A, A)`. -/
theorem isAdicSpectrumOver_discrete (h : P.IsSheafy) :
    IsAdicSpectrumOver (discreteChart P hP h) (Y := Spa.valuedSpace P h) (discreteToSpf P hP h)
      P := by
  refine ⟨PresheafedSpace.restrictTopIso (Spa.valuedSpace P h).toPresheafedSpace,
    fun y => ⟨rfl, fun a => ?_, fun a b => ?_⟩⟩
  · exact (germ_toStructureSections P y.1 _ _ a).trans (germ_toStructureSections P y.1 _ _ a).symm
  · exact (iff_of_eq (congrArg₂ (StalkValuation.stalkRel y.1)
      (germ_toStructureSections P y.1 _ _ a) (germ_toStructureSections P y.1 _ _ b))).trans
        (StalkValuation.stalkRel_germ_toStructureSections_iff y.1 a b)

/-- Squaring, on a topological ring in which `2 = 0`. -/
def squareHom (R : TopCommRingCat.{u}) (h : (2 : R) = 0) : R ⟶ R :=
  ⟨{ toFun := fun s => s ^ 2
     map_one' := one_pow 2
     map_mul' := fun s t => mul_pow s t 2
     map_zero' := zero_pow two_ne_zero
     map_add' := fun s t => by rw [add_sq, h, zero_mul, zero_mul, add_zero] }, continuous_pow 2⟩

/-- The specialisation map `Spa(A, A) → Spf A`, with each function replaced by its square, for a
discrete ring `A` in which `2 = 0`. -/
def squareToSpf (h : P.IsSheafy) (h2 : (2 : A) = 0) : (Spa.valuedSpace P h).toPresheafedSpace ⟶
    (discreteStructureSheaf P hP h).toSheafedSpace.toPresheafedSpace :=
  ⟨specialize P hP,
    { app := fun V => squareHom (TopCommRingCat.of (Spa.structureSections P
          ((Opens.map (specialize P hP)).obj V.unop : Set (Spa P)))) (by
        have := congrArg (Spa.toStructureSections P
          ((Opens.map (specialize P hP)).obj V.unop : Set (Spa P))) h2
        rwa [map_ofNat, map_zero] at this)
      naturality := fun V W i => Subtype.ext (RingHom.ext fun s =>
        (map_pow (Spa.structureSections.restrict P ((Opens.map (specialize P hP)).map i.unop).le)
          s 2).symm) }⟩

/-- The function `a` on `Spf A` goes to `a²`. -/
theorem chartGerm_squareToSpf (h : P.IsSheafy) (h2 : (2 : A) = 0) (y : Spa P) (a : A) :
    chartGerm (discreteChart P hP h) (Y := Spa.valuedSpace P h) (squareToSpf P hP h h2)
      ⟨y, trivial⟩ a = StalkValuation.germ ⊤ y trivial (Spa.toStructureSections P _ (a ^ 2)) := by
  refine Eq.trans ?_ (germ_toStructureSections P y ((Opens.map (specialize P hP)).obj
    ((discreteChart P hP h).U.isOpenEmbedding.functor.obj ((Opens.map
      (discreteChart P hP h).iso.hom.hom.base).obj ⊤))) ⟨⟨_, trivial⟩, trivial, rfl⟩ (a ^ 2))
  exact congrArg (StalkValuation.germ _ y _) (map_pow (Spa.toStructureSections P _) a 2).symm

/-- In a discrete domain the functions `t` and `a²` on `Spa(A, A)` agree at the trivial valuation of
`A` only for `t = a²`. -/
theorem eq_sq_of_germ_eq [IsDomain A] (t a : A)
    (e : StalkValuation.germ ⊤ (Spa.DiscreteRing.primePoint P ⟨⊥, Ideal.isPrime_bot⟩) trivial
        (Spa.toStructureSections P _ t) =
      StalkValuation.germ ⊤ (Spa.DiscreteRing.primePoint P ⟨⊥, Ideal.isPrime_bot⟩) trivial
        (Spa.toStructureSections P _ (a ^ 2))) : t = a ^ 2 := by
  let y := Spa.DiscreteRing.primePoint P ⟨⊥, Ideal.isPrime_bot⟩
  have h0 : y.1.vle (t - a ^ 2) 0 := by
    refine (StalkValuation.stalkRel_germ_toStructureSections_iff y _ _).1 ?_
    have e0 : StalkValuation.germ ⊤ y trivial (Spa.toStructureSections P _ (t - a ^ 2)) =
        StalkValuation.germ ⊤ y trivial (Spa.toStructureSections P _ 0) := by
      rw [map_sub, map_zero]
      exact (map_sub _ _ _).trans ((sub_eq_zero.2 e).trans (map_zero _).symm)
    rw [e0]
    exact (StalkValuation.stalkRel_germ_toStructureSections_iff y 0 0).2
      ((y.1.vle_total 0 0).elim id id)
  exact sub_eq_zero.1 ((Spa.DiscreteRing.primePoint_vle_zero_iff P _ _).1 h0)

/-- Replacing each function by its square does not give the adic spectrum of a discrete domain `A`
with `2 = 0` in which some element is no square. -/
theorem not_isAdicSpectrumOver_square [IsDomain A] (h : P.IsSheafy) (h2 : (2 : A) = 0) (t : A)
    (ht : ¬ IsSquare t) : ¬ IsAdicSpectrumOver (discreteChart P hP h) (Y := Spa.valuedSpace P h)
      (squareToSpf P hP h h2) P := by
  intro hf
  have : DiscreteTopology (discreteChart P hP h).A := inferInstanceAs (DiscreteTopology A)
  obtain ⟨(a : A), ha⟩ := exists_chartGerm_eq (discreteChart P hP h) (Y := Spa.valuedSpace P h)
    (squareToSpf P hP h h2) P hf (Spa.toStructureSections P _ t)
  let y := Spa.DiscreteRing.primePoint P ⟨⊥, Ideal.isPrime_bot⟩
  have e := (germ_toStructureSections P y ((Opens.map (specialize P hP)).obj
    (discreteChart P hP h).U) trivial t).symm.trans
      ((ha ⟨y, trivial⟩).trans (chartGerm_squareToSpf P hP h h2 y a))
  exact ht ⟨a, by rw [← sq]; exact eq_sq_of_germ_eq P t a e⟩

end Discrete

end SpfSanity

