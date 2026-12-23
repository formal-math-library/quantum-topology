import Canon.AlgebraicTopology.StableHomotopy.SuperLine
import Canon.AlgebraicTopology.StableHomotopy.AndersonDual.Sanity
import Canon.AlgebraicTopology.StableHomotopy.BrownComenetzDual.Sanity
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.AndersonSpectrum.Sanity
import Canon.AlgebraicTopology.StableHomotopy.SignTwist.Sanity
import Canon.AlgebraicTopology.StableHomotopy.TrivialAction.Sanity
import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.LoopEquiv
import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.WeakEquivalence
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.HomotopyGroup.LoopCurry
import Canon.Lemmas.StableHomotopy.DeformationClassDegree
import Canon.Lemmas.StableHomotopy.HomotopyFixedPointCounit
import Canon.Lemmas.Topology.LoopSpaceComponents

/-!
# Tests for the spectra of higher super lines

The point spectrum has no spectra of super lines, and the spectra of super lines of a given `J`
are unique up to unique isomorphisms matching their classes and characters; the point is not the
homotopy fixed point spectrum of the sphere; the identification of `J` with `J^γ ∧ S^{σ-1}` is an isomorphism, and so the
pullback map exists and is unique. Through the identification `I_{ℤ(1)H}` is the homotopy fixed
point spectrum of the trivial action and the pullback map is the adjunct of the identity; it is
not zero, and on the point it is the identity of the point. The space of complex super `0`-lines
is not connected: an `Ω`-spectrum with connected `0`-th space has no `π_0`.
-/

noncomputable section

/-- Every spectrum is isomorphic, in the homotopy category of spectra, to an `Ω`-spectrum. -/
theorem SequentialSpectrum.exists_hasLoopSpaces_iso (X : SequentialSpectrum.{0}) :
    ∃ Y : SequentialSpectrum.{0}, Y.HasLoopSpaces ∧ Nonempty
      (SequentialSpectrum.toHomotopyCategory.obj X ≅ SequentialSpectrum.toHomotopyCategory.obj Y) :=
  ⟨FoundationalLemmas.OmegaReplacement.replacementObj X,
    fun n => ⟨FoundationalLemmas.OmegaReplacement.loopEquiv X n, fun _ _ => rfl⟩,
    ⟨@CategoryTheory.asIso _ _ _ _ _ (SequentialSpectrum.weakEquivalences.Q_inverts _
      (FoundationalLemmas.OmegaReplacement.weakEquivalences_toReplacement X))⟩⟩

namespace SequentialSpectrum.HasLoopSpaces

open scoped unitInterval Topology Topology.Homotopy

variable {X : SequentialSpectrum.{0}} (h : X.HasLoopSpaces)

include h

/-- In an `Ω`-spectrum a trivial `π_m` of one space gives a trivial `π_{m+1}` of the next. -/
theorem subsingleton_homotopyGroup_succ (k m : ℕ) [Nonempty (Fin m)]
    (hk : Subsingleton (HomotopyGroup (Fin m) (X.space k) (X.base k))) :
    Subsingleton (HomotopyGroup (Fin (m + 1)) (X.space (k + 1)) (X.base (k + 1))) := by
  obtain ⟨e, he⟩ := h k
  have hb : e.toFun (X.base k) = Path.refl (X.base (k + 1)) :=
    Path.ext (funext fun t => (he _ t).trans (X.structMap_base k t))
  suffices Subsingleton (HomotopyGroup (Fin m) (Path (X.base (k + 1)) (X.base (k + 1)))
      (Path.refl _)) from (HomotopyGroup.loopsEquiv m).symm.toEquiv.subsingleton
  rw [HomotopyGroup.subsingleton_iff]
  intro γ
  obtain ⟨L⟩ := e.left_inv
  have hj : Joined (X.base k) (e.invFun (Path.refl _)) :=
    (hb ▸ ⟨L.evalAt (X.base k)⟩ : Joined (e.invFun (Path.refl _)) (X.base k)).symm
  have hx := HomotopyGroup.subsingleton_of_joined hj hk
  rw [HomotopyGroup.subsingleton_iff] at hx
  obtain ⟨F⟩ := hx (GenLoop.map e.invFun γ)
  obtain ⟨R⟩ := e.right_inv
  let A : ContinuousMap.Homotopy γ.1 ((e.toFun.comp e.invFun).comp γ.1) :=
    { toFun := fun q => R (σ q.1, γ q.2)
      continuous_toFun := R.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (γ.1.continuous.comp continuous_snd))
      map_zero_left := fun y => by
        rw [unitInterval.symm_zero, ContinuousMap.Homotopy.apply_one]
        rfl
      map_one_left := fun y => by
        rw [unitInterval.symm_one, ContinuousMap.Homotopy.apply_zero]
        rfl }
  let B : ContinuousMap.Homotopy ((e.toFun.comp e.invFun).comp γ.1)
      (ContinuousMap.const _ (e.toFun (e.invFun (Path.refl _)))) :=
    { toFun := fun q => e.toFun (F q)
      continuous_toFun := e.toFun.continuous.comp F.continuous
      map_zero_left := fun y => congrArg e.toFun (ContinuousMap.HomotopyWith.apply_zero F y)
      map_one_left := fun y => congrArg e.toFun (ContinuousMap.HomotopyWith.apply_one F y) }
  refine GenLoop.homotopic_const_of_homotopy γ (A.trans B) fun s y hy y' hy' => ?_
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact congrArg (fun p => R (_, p)) ((γ.2 y hy).trans (γ.2 y' hy').symm)
  · change e.toFun (F (_, y)) = e.toFun (F (_, y'))
    rw [F.eq_fst _ hy, F.eq_fst _ hy']
    exact congrArg (fun p => e.toFun (e.invFun p)) ((γ.2 y hy).trans (γ.2 y' hy').symm)

/-- An `Ω`-spectrum with connected `0`-th space has trivial `π_0`. -/
theorem subsingleton_homotopyGroup_zero (hc : Subsingleton (ZerothHomotopy (X.space 0))) :
    Subsingleton (X.homotopyGroup 0) := by
  have hk : ∀ k, Subsingleton
      (HomotopyGroup (Fin (k + 1)) (X.space (k + 1)) (X.base (k + 1))) := fun k => by
    induction k with
    | zero =>
      obtain ⟨e, -⟩ := h 0
      exact ((HomotopyGroup.pi1EquivFundamentalGroup).trans
        ((Path.zerothHomotopyEquivFundamentalGroup _).symm.trans
          e.zerothHomotopyEquiv.symm)).subsingleton
    | succ k ih => exact h.subsingleton_homotopyGroup_succ (k + 1) (k + 1) ih
  refine ⟨fun a b => ?_⟩
  obtain ⟨i, x, rfl⟩ := X.homotopyGroupOf_surjective 0 a
  obtain ⟨j, y, rfl⟩ := X.homotopyGroupOf_surjective 0 b
  have key : ∀ j (z : X.Stage (0 : ℤ).toNat ((-(0 : ℤ)).toNat + 2) j), z = 1 := fun j z => by
    have : ∀ m, m = 0 + 2 + j → Subsingleton (HomotopyGroup (Fin m) (X.space m) (X.base m)) := by
      rintro m rfl
      rw [show 0 + 2 + j = j + 1 + 1 by omega]
      exact hk (j + 1)
    exact (this _ rfl).elim z _
  rw [key i x, key j y, map_one, map_one]

end SequentialSpectrum.HasLoopSpaces

namespace GSpectrum

open CategoryTheory

/-- The point spectrum has no spectra of super lines: it is no `I_{ℤ(1)}`. -/
theorem SuperLineSpectra.isEmpty_point : IsEmpty (SuperLineSpectra SequentialSpectrum.point.{0}) :=
  ⟨fun S => SequentialSpectrum.not_isAndersonDual_point 0 S.isSuperLines.1⟩

/-- A homotopy fixed point spectrum is unique: two of them are related by exactly one isomorphism
of the homotopy category of spectra that matches their classes. -/
theorem IsHomotopyFixedPointSpectrum.existsUnique_iso {X : GSpectrum.{0} ℤˣ}
    {F F' : SequentialSpectrum.{0}} {ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) X}
    {ev' : BorelHomotopyClasses ((trivial ℤˣ).obj F') X} (h : IsHomotopyFixedPointSpectrum ev)
    (h' : IsHomotopyFixedPointSpectrum ev') :
    ∃! e : SequentialSpectrum.toHomotopyCategory.obj F ≅
        SequentialSpectrum.toHomotopyCategory.obj F',
      (Action.trivialHomotopyFunctor ℤˣ).map e.hom ≫ ev' = ev := by
  obtain ⟨f, hf⟩ := (h' F).2 ev
  obtain ⟨g, hg⟩ := (h F').2 ev'
  simp only at hf hg
  have key : ∀ {A B : SequentialSpectrum.{0}} (u : SequentialSpectrum.HomotopyClasses A B)
      (v : SequentialSpectrum.HomotopyClasses B A) (c : BorelHomotopyClasses ((trivial ℤˣ).obj A) X)
      (d : BorelHomotopyClasses ((trivial ℤˣ).obj B) X),
      (Action.trivialHomotopyFunctor ℤˣ).map u ≫ d = c →
      (Action.trivialHomotopyFunctor ℤˣ).map v ≫ c = d →
      (Action.trivialHomotopyFunctor ℤˣ).map (u ≫ v) ≫ c =
        (Action.trivialHomotopyFunctor ℤˣ).map (𝟙 _) ≫ c := fun u v c d hu hv => by
    rw [CategoryTheory.Functor.map_id]
    exact ((congrArg (· ≫ c) (Functor.map_comp _ u v)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hv).trans hu))).trans (Category.id_comp c).symm
  exact ⟨⟨f, g, (h F).1 (key f g _ _ hf hg), (h' F').1 (key g f _ _ hg hf)⟩, hf,
    fun e he => Iso.ext ((h' F).1 (he.trans hf.symm))⟩

/-- The spectrum of higher real super lines is unique up to a unique isomorphism. -/
theorem SuperLineSpectra.existsUnique_real_iso {J : SequentialSpectrum.{0}}
    (S S' : SuperLineSpectra J) :
    ∃! e : SequentialSpectrum.toHomotopyCategory.obj S.real ≅
        SequentialSpectrum.toHomotopyCategory.obj S'.real,
      (Action.trivialHomotopyFunctor ℤˣ).map e.hom ≫ S'.realCounit = S.realCounit :=
  S.isSuperLines.2.2.1.existsUnique_iso S'.isSuperLines.2.2.1

/-- The spectrum of higher Hermitian super lines is unique up to a unique isomorphism. -/
theorem SuperLineSpectra.existsUnique_hermitian_iso {J : SequentialSpectrum.{0}}
    (S S' : SuperLineSpectra J) :
    ∃! e : SequentialSpectrum.toHomotopyCategory.obj S.hermitian ≅
        SequentialSpectrum.toHomotopyCategory.obj S'.hermitian,
      (Action.trivialHomotopyFunctor ℤˣ).map e.hom ≫ S'.hermitianCounit = S.hermitianCounit :=
  S.isSuperLines.2.2.2.1.existsUnique_iso S'.isSuperLines.2.2.2.1

/-- The spectrum of higher flat complex super lines is unique up to a unique isomorphism. -/
theorem SuperLineSpectra.existsUnique_flatComplex_iso {J : SequentialSpectrum.{0}}
    (S S' : SuperLineSpectra J) :
    ∃! e : SequentialSpectrum.toHomotopyCategory.obj S.flatComplex ≅
        SequentialSpectrum.toHomotopyCategory.obj S'.flatComplex,
      SequentialSpectrum.pullbackCharacter S'.character e.hom = S.character :=
  S.isSuperLines.2.2.2.2.existsUnique_iso S'.isSuperLines.2.2.2.2

/-- The complex super lines have `π_0 = ℤ(1) ≅ ℤ` and no `π_{-1}`, and the flat ones have
`π_0 = ℂˣ`: there is no shift. -/
theorem SuperLineSpectra.homotopyGroups {J : SequentialSpectrum.{0}} (S : SuperLineSpectra J) :
    Nonempty (J.homotopyGroup 0 ≃* Multiplicative ℤ) ∧ Subsingleton (J.homotopyGroup (-1)) ∧
      Function.Bijective S.character :=
  ⟨S.isSuperLines.1.nonempty_mulEquiv_int,
    by simpa using S.isSuperLines.1.subsingleton_homotopyGroup_sub_one,
    S.isSuperLines.2.2.2.2.bijective_character⟩

/-- The space `J.space 0` of complex super `0`-lines is not connected. -/
theorem SuperLineSpectra.nontrivial_zerothHomotopy {J : SequentialSpectrum.{0}}
    (S : SuperLineSpectra J) : Nontrivial (ZerothHomotopy (J.space 0)) :=
  not_subsingleton_iff_nontrivial.1 fun h => by
    obtain ⟨φ⟩ := S.isSuperLines.1.nonempty_mulEquiv_int
    have := S.isSuperLines.2.1.subsingleton_homotopyGroup_zero h
    exact not_subsingleton (Multiplicative ℤ) φ.symm.toEquiv.subsingleton

/-- Restricting the real super lines to the complex ones is zero on `π_0`: there `γ` acts by `-1`
on `ℤ(1)`, which has no element of order two. The fixed points of the untwisted `J` split `J`
off instead. -/
theorem SuperLineSpectra.restriction_eq_one {J : SequentialSpectrum.{0}} (S : SuperLineSpectra J)
    (z : S.real.homotopyGroup 0) :
    ((SequentialSpectrum.hoHomotopyGroupCommGrp 0).map (hoForget.map S.realCounit)).hom z = 1 := by
  obtain ⟨φ⟩ := S.isSuperLines.1.nonempty_mulEquiv_int
  have h := hoForget_map_actMap S.realCounit (-1) 0 z
  rw [show SequentialSpectrum.Hom.homotopyGroupMap (((trivial ℤˣ).obj S.real).actMap (-1)) 0 z = z
    from SequentialSpectrum.Hom.homotopyGroupMap_id _ z] at h
  set v := ((SequentialSpectrum.hoHomotopyGroupCommGrp 0).map (hoForget.map S.realCounit)).hom z
  have h2 : v = v⁻¹ := h.trans (homotopyGroupMap_actHom_gammaTwist_trivial J 0 v)
  obtain ⟨u, hu⟩ := (J.weakEquivalences_loopUnit 0).2 v
  have h3 : u = u⁻¹ := (J.weakEquivalences_loopUnit 0).1
    (hu.trans (h2.trans ((congrArg (·⁻¹) hu).symm.trans (map_inv _ u).symm)))
  have h4 := congrArg (Multiplicative.toAdd ∘ φ) h3
  simp only [Function.comp_apply, map_inv, toAdd_inv] at h4
  have h5 : u = 1 := φ.injective (Multiplicative.toAdd.injective (by
    rw [map_one, toAdd_one]; omega))
  exact hu.symm.trans ((congrArg _ h5).trans (map_one _))

/-- The point is not the homotopy fixed point spectrum of the sphere with the trivial action. -/
theorem not_isHomotopyFixedPointSpectrum_point
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj SequentialSpectrum.point.{0})
      ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})) :
    ¬ IsHomotopyFixedPointSpectrum ev := fun h => by
  obtain ⟨f, hf⟩ := (h SequentialSpectrum.sphereSpectrum).2 (𝟙 _)
  let F := GSpectrumTrivialSanity.hoForget ℤˣ ⋙ SequentialSpectrum.hoHomotopyGroup 0
  have hs : Subsingleton (SequentialSpectrum.point.{0}.homotopyGroup 0) := inferInstance
  have h' : ∀ z, F.map ev (F.map ((Action.trivialHomotopyFunctor ℤˣ).map f) z) = z := fun z => by
    let u := (Action.trivialHomotopyFunctor ℤˣ).map f
    have e : F.map u ≫ F.map ev = 𝟙 _ :=
      (F.map_comp u ev).symm.trans ((congrArg F.map hf).trans (F.map_id _))
    exact (types_comp_apply (F.map u) (F.map ev) z).symm.trans
      (congrArg (fun φ : F.obj _ ⟶ F.obj _ => φ z) e)
  exact not_subsingleton (SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup 0)
    ⟨fun a b => (h' a).symm.trans ((congrArg (F.map ev) (hs.elim _ _)).trans (h' b))⟩

variable (J : SequentialSpectrum.{0})

/-- The twists `γ` and `σ - 1` cancel: the canonical class is an isomorphism. -/
theorem isIso_barStarClass : IsIso (barStarClass J) := by
  have h : IsIso ((toBorelHomotopyCategory ℤˣ).map (loopUnit ((trivial ℤˣ).obj J))) :=
    MorphismProperty.Q_inverts (borelWeakEquivalences ℤˣ) _ J.weakEquivalences_loopUnit
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h (Iso.isIso_inv _)

/-- The pullback map exists and is unique. -/
theorem existsUnique_isPullbackToHermitian {F : SequentialSpectrum.{0}}
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (deltaTwist (gammaTwist ((trivial ℤˣ).obj J))))
    (h : IsHomotopyFixedPointSpectrum ev) : ∃! f, IsPullbackToHermitian ev f := by
  obtain ⟨f, hf, huniq⟩ := (h J).existsUnique (barStarClass J)
  exact ⟨f, ⟨h, hf⟩, fun g hg => huniq g hg.2⟩

/-- The pullback map is split by every class whose value on it is the identity: `J` is a summand
of `I_{ℤ(1)H}`. -/
theorem exists_retraction {F : SequentialSpectrum.{0}}
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (deltaTwist (gammaTwist ((trivial ℤˣ).obj J))))
    {f : SequentialSpectrum.HomotopyClasses J F} (h : IsPullbackToHermitian ev f) :
    ∃ r : SequentialSpectrum.HomotopyClasses F J, f ≫ r = 𝟙 _ := by
  have hi := isIso_barStarClass J
  let c := @CategoryTheory.inv _ _ _ _ (barStarClass J) hi
  have h1 : (Action.trivialHomotopyFunctor ℤˣ).map f ≫ (ev ≫ c) = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) h.2).trans
      (@IsIso.hom_inv_id _ _ _ _ _ hi))
  refine ⟨(GSpectrumTrivialSanity.hoForget ℤˣ).map (ev ≫ c), ?_⟩
  have h2 := (((GSpectrumTrivialSanity.hoForget ℤˣ).map_comp _ _).symm.trans
    (congrArg (GSpectrumTrivialSanity.hoForget ℤˣ).map h1)).trans
      ((GSpectrumTrivialSanity.hoForget ℤˣ).map_id _)
  have h3 := Functor.congr_hom
    (GSpectrumTrivialSanity.trivialHomotopyFunctor_comp_hoForget (G := ℤˣ)) f
  refine Eq.trans (congrArg (fun φ => φ ≫ _) ?_) h2
  exact (h3.trans ((Category.id_comp _).trans (Category.comp_id _))).symm

/-- Through the identification `J^γ ∧ S^{σ-1} ≅ J` the spectrum `I_{ℤ(1)H}` is the homotopy fixed
point spectrum of `J` with the trivial action, the mapping spectrum out of `Bℤ/2₊`, and the
pullback map is the adjunct of the identity of `J`: pulling back along `Bℤ/2 → pt`. -/
theorem IsPullbackToHermitian.isHomotopyFixedPointSpectrum_trivial {F : SequentialSpectrum.{0}}
    {ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (deltaTwist (gammaTwist ((trivial ℤˣ).obj J)))}
    {f : SequentialSpectrum.HomotopyClasses J F} (h : IsPullbackToHermitian ev f) :
    ∃ c : BorelHomotopyClasses (deltaTwist (gammaTwist ((trivial ℤˣ).obj J))) ((trivial ℤˣ).obj J),
      IsHomotopyFixedPointSpectrum (ev ≫ c) ∧
        (Action.trivialHomotopyFunctor ℤˣ).map f ≫ ev ≫ c = 𝟙 _ := by
  have hi := isIso_barStarClass J
  refine ⟨@CategoryTheory.inv _ _ _ _ (barStarClass J) hi, fun A => ?_,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.2).trans
      (@IsIso.hom_inv_id _ _ _ _ _ hi))⟩
  have e : (fun g : SequentialSpectrum.HomotopyClasses A F =>
      (Action.trivialHomotopyFunctor ℤˣ).map g ≫ ev ≫
        @CategoryTheory.inv _ _ _ _ (barStarClass J) hi) =
      (fun x => x ≫ @CategoryTheory.inv _ _ _ _ (barStarClass J) hi) ∘
        fun g : SequentialSpectrum.HomotopyClasses A F =>
          (Action.trivialHomotopyFunctor ℤˣ).map g ≫ ev :=
    funext fun g => (Category.assoc _ _ _).symm
  refine (congrArg Function.Bijective e).mpr ?_
  exact ((asIso (@CategoryTheory.inv _ _ _ _ (barStarClass J) hi)).homToEquiv).bijective.comp
    (h.1 A)

/-- An adjunct of the identification is a split monomorphism, by a point of `Bℤ/2`. -/
theorem IsBarStarAdjunct.exists_retraction {F : SequentialSpectrum.{0}}
    {ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (deltaTwist (gammaTwist ((trivial ℤˣ).obj J)))}
    {f : SequentialSpectrum.HomotopyClasses J F} (h : IsBarStarAdjunct ev f) :
    ∃ r : SequentialSpectrum.HomotopyClasses F J, f ≫ r = 𝟙 _ := by
  have hi := isIso_barStarClass J
  let c := @CategoryTheory.inv _ _ _ _ (barStarClass J) hi
  have h1 : (Action.trivialHomotopyFunctor ℤˣ).map f ≫ (ev ≫ c) = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) h).trans
      (@IsIso.hom_inv_id _ _ _ _ _ hi))
  refine ⟨(GSpectrumTrivialSanity.hoForget ℤˣ).map (ev ≫ c), ?_⟩
  have h2 := (((GSpectrumTrivialSanity.hoForget ℤˣ).map_comp _ _).symm.trans
    (congrArg (GSpectrumTrivialSanity.hoForget ℤˣ).map h1)).trans
      ((GSpectrumTrivialSanity.hoForget ℤˣ).map_id _)
  have h3 := Functor.congr_hom
    (GSpectrumTrivialSanity.trivialHomotopyFunctor_comp_hoForget (G := ℤˣ)) f
  refine Eq.trans (congrArg (fun φ => φ ≫ _) ?_) h2
  exact (h3.trans ((Category.id_comp _).trans (Category.comp_id _))).symm

/-- No zero map is the pullback map of an `I_{ℤ(1)}`. -/
theorem IsPullbackToHermitian.ne_zero {F : SequentialSpectrum.{0}}
    {ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (deltaTwist (gammaTwist ((trivial ℤˣ).obj J)))}
    (hJ : J.IsAndersonDual 0) : ¬ IsPullbackToHermitian ev 0 := fun h => by
  obtain ⟨r, hr⟩ := exists_retraction J ev h
  rw [Limits.zero_comp] at hr
  have hz : (Limits.IsZero (SequentialSpectrum.toHomotopyCategory.obj J)) :=
    (Limits.IsZero.iff_id_eq_zero _).2 hr.symm
  exact hJ.isEmpty_iso_point.false
    (hz.isTerminal.uniqueUpToIso SequentialSpectrum.pointIsTerminalHo)

/-- With nothing to pull back the pullback map exists: on the point the homotopy fixed points are
the point and the map is its identity. -/
theorem exists_isPullbackToHermitian_point :
    ∃ ev : BorelHomotopyClasses ((trivial ℤˣ).obj SequentialSpectrum.point.{0})
        (deltaTwist (gammaTwist ((trivial ℤˣ).obj SequentialSpectrum.point.{0}))),
      IsPullbackToHermitian ev (𝟙 _) := by
  let X := deltaTwist (gammaTwist ((trivial ℤˣ).obj SequentialSpectrum.point.{0}))
  have hX : borelWeakEquivalences ℤˣ (toPoint X) := fun k => by
    have hs : Subsingleton (X.toSequentialSpectrum.homotopyGroup k) :=
      (((SequentialSpectrum.point.suspension.loop).weakEquivalences_loopUnit k).comp
        (SequentialSpectrum.point.{0}.weakEquivalences_loopUnit k)).2.subsingleton
    exact ⟨fun _ _ _ => hs.elim _ _, fun _ =>
      ⟨1, Subsingleton.elim (α := SequentialSpectrum.point.{0}.homotopyGroup k) _ _⟩⟩
  have := MorphismProperty.Q_inverts _ _ hX
  have hterm := Limits.IsTerminal.ofIso (pointIsTerminalHo ℤˣ)
    (asIso ((toBorelHomotopyCategory ℤˣ).map (toPoint X))).symm
  exact ⟨hterm.from _, fun A => ⟨fun _ _ _ => SequentialSpectrum.pointIsTerminalHo.hom_ext _ _,
    fun c => ⟨0, hterm.hom_ext _ _⟩⟩, hterm.hom_ext _ _⟩

/-- Every spectrum `J` has the pullback map: the homotopy fixed points of `J^γ ∧ S^{σ-1}` exist, and
`J` is a summand of them, so that the map is injective on all homotopy groups. -/
theorem exists_isPullbackToHermitian_injective : ∃ (F : SequentialSpectrum.{0})
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F)
      (deltaTwist (gammaTwist ((trivial ℤˣ).obj J))))
    (f : SequentialSpectrum.HomotopyClasses J F), IsPullbackToHermitian ev f ∧
      ∀ k : ℤ, Function.Injective ((SequentialSpectrum.hoHomotopyGroupCommGrp k).map f).hom := by
  obtain ⟨adj⟩ := GSpectrumTrivialSanity.nonempty_adjunction_homotopyFixedPointFunctor
    (FoundationalLemmas.HomotopyFixedPointFunctorSanity.isEuclideanNeighborhoodRetract_of_finite ℤˣ)
  obtain ⟨F, ev, f, hf⟩ := exists_isPullbackToHermitian adj J
  obtain ⟨r, hr⟩ := exists_retraction J ev hf
  refine ⟨F, ev, f, hf, fun k => Function.LeftInverse.injective
    (g := ((SequentialSpectrum.hoHomotopyGroupCommGrp k).map r).hom) fun x => ?_⟩
  have h1 := congrArg (fun φ => ((SequentialSpectrum.hoHomotopyGroupCommGrp k).map φ).hom x) hr
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h1
  exact h1

open FurtherNotions.TheorySpaces

/-- **The pullback map `I_{ℤ(1)} → I_{ℤ(1)H}`** of the Anderson dual of the sphere spectrum exists. It
is not zero on `π_0`: its source has `π_0 = 2πi ℤ`, which it maps injectively. -/
theorem exists_isPullbackToHermitian_andersonDual : ∃ (F : SequentialSpectrum.{0})
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F)
      (deltaTwist (gammaTwist ((trivial ℤˣ).obj andersonDual))))
    (f : SequentialSpectrum.HomotopyClasses andersonDual F), IsPullbackToHermitian ev f ∧
      ∃ x, ((SequentialSpectrum.hoHomotopyGroupCommGrp 0).map f).hom x ≠ 1 := by
  obtain ⟨F, ev, f, hf, hinj⟩ := exists_isPullbackToHermitian_injective andersonDual
  obtain ⟨φ, hφ, hr⟩ := FurtherNotions.AndersonSpectrumSanity.exists_periods_andersonDual
  obtain ⟨x, hx⟩ : Multiplicative.ofAdd (2 * Real.pi * Complex.I) ∈ Set.range φ :=
    hr ▸ ⟨1, by simp⟩
  refine ⟨F, ev, f, hf, x, fun h => ?_⟩
  have h1 : x = 1 := hinj 0 (h.trans (map_one _).symm)
  rw [h1, map_one] at hx
  exact Complex.two_pi_I_ne_zero (congrArg Multiplicative.toAdd hx).symm

/-- Every spectrum with an involution has homotopy fixed points. -/
theorem exists_isHomotopyFixedPointSpectrum_of_finite (X : GSpectrum.{0} ℤˣ) :
    ∃ (F : SequentialSpectrum.{0}) (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) X),
      IsHomotopyFixedPointSpectrum ev := by
  obtain ⟨adj⟩ := GSpectrumTrivialSanity.nonempty_adjunction_homotopyFixedPointFunctor
    (FoundationalLemmas.HomotopyFixedPointFunctorSanity.isEuclideanNeighborhoodRetract_of_finite ℤˣ)
  exact exists_isHomotopyFixedPointSpectrum adj X

/-- An `I_{ℤ(1)}` that is an `Ω`-spectrum has spectra of super lines. -/
theorem SuperLineSpectra.nonempty (hJ : J.IsAndersonDual 0) (hL : J.HasLoopSpaces) :
    Nonempty (SuperLineSpectra J) := by
  obtain ⟨R, ρ, hR⟩ := exists_isHomotopyFixedPointSpectrum_of_finite
    (gammaTwist ((trivial ℤˣ).obj J))
  obtain ⟨H, η, hH⟩ := exists_isHomotopyFixedPointSpectrum_of_finite
    (deltaTwist (gammaTwist ((trivial ℤˣ).obj J)))
  obtain ⟨-, I, -, ε, -, -, hI, -⟩ := isExponentialFiber_andersonDual
  exact ⟨⟨R, ρ, H, η, I, ε, hJ, hL, hR, hH, hI⟩⟩

/-- **The spectra of super lines exist**, by Serre's theorem that the positive stable stems are
torsion groups: the Anderson dual of the sphere spectrum is isomorphic to an `Ω`-spectrum, which has
them. -/
theorem SuperLineSpectra.exists_nonempty
    (hS : ∀ j : ℕ, 0 < j → IsMulTorsion (SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup j)) :
    ∃ J : SequentialSpectrum.{0}, Nonempty (SequentialSpectrum.toHomotopyCategory.obj andersonDual ≅
      SequentialSpectrum.toHomotopyCategory.obj J) ∧ Nonempty (SuperLineSpectra J) := by
  obtain ⟨J, hL, ⟨e⟩⟩ := SequentialSpectrum.exists_hasLoopSpaces_iso andersonDual
  have h := FurtherNotions.AndersonSpectrumSanity.isAndersonDual_suspension hS 0
  exact ⟨J, ⟨e⟩, SuperLineSpectra.nonempty J (h.of_iso e) hL⟩

/-- The Hermitian super lines receive exactly one pullback map from the complex ones, and with
it they are the homotopy fixed points of the trivial action on `J`. -/
theorem SuperLineSpectra.existsUnique_pullback (S : SuperLineSpectra J) :
    ∃! f, IsPullbackToHermitian S.hermitianCounit f :=
  existsUnique_isPullbackToHermitian J S.hermitianCounit S.isSuperLines.2.2.2.1

end GSpectrum

end
