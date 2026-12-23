/-
The one-cell sphere spectrum over the indexing set with one member.
-/
import Canon.AlgebraicTopology.Spectrum.CellularChains

/-!
# The sphere with one cell as a filtered cell spectrum

Over an indexing set with one member a spectrum is a based space, so that small cell spectra can be
written down.  `CoordinateFree.Spectrum.CWModel.cw` is the spectrum `CS⁻¹/S⁻¹` over `{ℝ}` with its
one cell `S⁻¹ → CS⁻¹`, filtered by `*` in negative degrees and by the whole spectrum from degree
`0` on.

* `CoordinateFree.Spectrum.CWModel.unitSpectrum`: the zero spectrum.
* `CoordinateFree.Spectrum.CWModel.pointedSpectrum`: the spectrum of a based space over an indexing
  set with one member.
* `CoordinateFree.Spectrum.CWModel.not_isZero_sphereCofiber`: the sphere is not a zero spectrum.
* `CoordinateFree.Spectrum.CWModel.cw_mem_stage_iff`,
  `CoordinateFree.Spectrum.CWModel.cw_attach_factors`: the filtration is the one by skeleta.
-/

open CategoryTheory Limits OnePoint Topology unitInterval

universe u v w

noncomputable section

namespace CoordinateFree.Spectrum.CWModel

section Zero

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {R : Type w} [CommRing R]

/-- The spectrum with every level a point. -/
def unitPre (A : IndexingSet U) : Prespectrum.{u, v} A where
  space _ := PUnit
  base _ := PUnit.unit
  structureMap _ _ _ := ContinuousMap.const _ PUnit.unit
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The zero spectrum `*`: every level a point. -/
def unitSpectrum (A : IndexingSet U) : Spectrum.{u, v} A :=
  ⟨unitPre A, fun V W h =>
    let e : PUnit ≃ₜ ContinuousMap.BasedMap (OnePoint.infty : OnePoint ↥(W.1 ⊓ V.1ᗮ))
        ((unitPre.{u, v} A).base W) :=
      { toFun := (unitPre.{u, v} A).adjointStructureMap V W h
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_const }
    e.isHomeomorph⟩

theorem isZero_unitSpectrum (A : IndexingSet U) : IsZero (unitSpectrum.{u, v} A) where
  unique_to Y := ⟨⟨⟨ObjectProperty.homMk (Prespectrum.constHom _ Y.obj)⟩, fun f =>
    ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun _ =>
      show f.hom.map V PUnit.unit = Y.obj.base V from f.hom.map_base V))⟩⟩
  unique_from Y := ⟨⟨⟨ObjectProperty.homMk (Prespectrum.constHom Y.obj _)⟩, fun _ =>
    ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ =>
      ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _))⟩⟩

/-- Two maps `X → Y` that factor through zero spectra are equal. -/
theorem comp_eq_comp_of_isZero {X Y Z Z' : Spectrum.{u, v} A} (hZ : IsZero Z) (hZ' : IsZero Z')
    (a : X ⟶ Z) (b : Z ⟶ Y) (c : X ⟶ Z') (d : Z' ⟶ Y) : a ≫ b = c ≫ d := by
  rw [hZ.eq_of_src b (hZ.to_ Z' ≫ d), ← Category.assoc, hZ'.eq_of_tgt (a ≫ hZ.to_ Z') c]

/-- A zero spectrum `Q` is the quotient of `𝟙 Q` by `𝟙 Q`. -/
theorem isQuotient_id_of_isZero {Q : Spectrum.{u, v} A} (hQ : IsZero Q) :
    IsQuotient (𝟙 Q) (𝟙 Q) :=
  ⟨Q, hQ, by
    rw [hQ.eq_of_src (hQ.from_ Q) (𝟙 Q), hQ.eq_of_src (hQ.to_ Q) (𝟙 Q)]
    exact IsPushout.of_id_fst⟩

/-- An isomorphism `φ` attaches no cells. -/
def attachCellsOfIsIso {X Y : Spectrum.{u, v} A} (φ : X ⟶ Y) [IsIso φ] :
    HomotopicalAlgebra.AttachCells.{v} (basicCell (A := A)) φ where
  ι := PEmpty
  π i := i.elim
  cofan₁ := Cofan.mk (unitSpectrum A) fun i => i.elim
  cofan₂ := Cofan.mk (unitSpectrum A) fun i => i.elim
  isColimit₁ := Cofan.IsColimit.mk _ (fun t => (isZero_unitSpectrum A).to_ t.pt)
    (fun _ j => j.elim) (fun _ _ _ => (isZero_unitSpectrum A).eq_of_src _ _)
  isColimit₂ := Cofan.IsColimit.mk _ (fun t => (isZero_unitSpectrum A).to_ t.pt)
    (fun _ j => j.elim) (fun _ _ _ => (isZero_unitSpectrum A).eq_of_src _ _)
  m := 𝟙 _
  hm i := i.elim
  g₁ := (isZero_unitSpectrum A).to_ X
  g₂ := (isZero_unitSpectrum A).to_ Y
  isPushout := IsPushout.of_vert_isIso ⟨(isZero_unitSpectrum A).eq_of_src _ _⟩

/-- The stages `X, Y, Y, …` of a relative cell complex with one round of cells. -/
def oneStepObj (X Y : Spectrum.{u, v} A) : ℕ → Spectrum.{u, v} A
  | 0 => X
  | _ + 1 => Y

/-- The maps of `oneStepObj`: `f : X → Y` out of stage `0`, identities otherwise. -/
def oneStepMap {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) :
    ∀ m n : ℕ, m ≤ n → (oneStepObj X Y m ⟶ oneStepObj X Y n)
  | 0, 0, _ => 𝟙 _
  | 0, _ + 1, _ => f
  | _ + 1, _ + 1, _ => 𝟙 _
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)

/-- The sequence `X → Y → Y → ⋯`. -/
def oneStepFunctor {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) : ℕ ⥤ Spectrum.{u, v} A where
  obj := oneStepObj X Y
  map g := oneStepMap f _ _ (leOfHom g)
  map_id n := by cases n <;> rfl
  map_comp {m n l} g g' := by
    have hmn := leOfHom g
    have hnl := leOfHom g'
    cases m <;> cases n <;> cases l <;>
      first
      | exact absurd hmn (Nat.not_succ_le_zero _)
      | exact absurd hnl (Nat.not_succ_le_zero _)
      | exact (Category.comp_id _).symm

/-- The cocone of `X → Y → Y → ⋯` with vertex `Y`. -/
def oneStepIncl {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) :
    oneStepFunctor f ⟶ (Functor.const ℕ).obj Y where
  app
    | 0 => f
    | _ + 1 => 𝟙 Y
  naturality {m n} g := by
    have hmn := leOfHom g
    cases m <;> cases n <;>
      first
      | exact absurd hmn (Nat.not_succ_le_zero _)
      | rfl

/-- `Y` is the colimit of `X → Y → Y → ⋯`. -/
def oneStepIsColimit {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) :
    IsColimit (Cocone.mk Y (oneStepIncl f)) where
  desc s := s.ι.app 1
  fac s j := by
    cases j with
    | zero => exact s.w (homOfLE (Nat.zero_le 1))
    | succ j =>
      refine (Category.id_comp _).trans ?_
      rw [← s.w (homOfLE (Nat.le_add_left 1 j) : (1 : ℕ) ⟶ j + 1)]
      exact Category.id_comp _
  uniq s m hm := (Category.id_comp m).symm.trans (hm 1)

/-- The relative basic-cell complex with the one round of cells `a` (at step `0`). -/
def relativeCellComplexOfAttachCells {X Y : Spectrum.{u, v} A} {f : X ⟶ Y}
    (a : HomotopicalAlgebra.AttachCells.{v} (basicCell (A := A)) f) :
    HomotopicalAlgebra.RelativeCellComplex.{v} (fun _ : ℕ => basicCell (A := A)) f where
  F := oneStepFunctor f
  isoBot := Iso.refl X
  incl := oneStepIncl f
  isColimit := oneStepIsColimit f
  fac := Category.id_comp f
  attachCells
    | 0, _ => a
    | _ + 1, _ => attachCellsOfIsIso (𝟙 Y)

/-- An isomorphism is a relative basic-cell complex with no cells. -/
theorem isCellAttachment_of_isIso {X Y : Spectrum.{u, v} A} (φ : X ⟶ Y) [IsIso φ] :
    IsCellAttachment φ :=
  ⟨relativeCellComplexOfAttachCells (attachCellsOfIsIso φ)⟩

/-- A homology theory vanishes on a zero spectrum, by exactness of `k_n(Q) → k_n(Q) → k_n(Q)`
along the identities. -/
theorem HomologyTheory.subsingleton_of_isZero (k : HomologyTheory A R) (n : ℤ)
    {Q : Spectrum.{u, v} A} (hQ : IsZero Q) : Subsingleton ((k.obj n).obj Q) := by
  have h := k.exact_map_map n _ _ (isCellAttachment_of_isIso (𝟙 Q)) (isQuotient_id_of_isZero hQ)
  rw [CategoryTheory.Functor.map_id, ModuleCat.hom_id] at h
  exact ⟨fun x y => ((h x).2 ⟨x, rfl⟩).trans ((h y).2 ⟨y, rfl⟩).symm⟩

end Zero

/-- The indexing set `{ℝ}` in `U = ℝ`. -/
noncomputable def lineIndexing : IndexingSet ℝ where
  carrier := {⊤}
  finiteDimensional_of_mem _ _ := inferInstance
  exists_le _ _ := ⟨⊤, rfl, le_top⟩

section OneMember

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Over a one-member indexing set, `W - V = V ∩ Vᗮ = 0`. -/
instance subsingleton_diff {A : IndexingSet U} [Subsingleton A] (V W : A) :
    Subsingleton ↥(W.1 ⊓ V.1ᗮ) := by
  obtain rfl := Subsingleton.elim V W
  refine ⟨fun a b => Subtype.ext ?_⟩
  have key : ∀ x : ↥(V.1 ⊓ V.1ᗮ), (x : U) = 0 := fun x =>
    (Submodule.mem_bot ℝ).1 ((Submodule.inf_orthogonal_eq_bot V.1) ▸ x.2)
  rw [key a, key b]

instance discrete_sphere_diff {A : IndexingSet U} [Subsingleton A] (V W : A) :
    DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- Over a one-member indexing set every prespectrum is a spectrum. -/
theorem isSpectrum_of_subsingleton {A : IndexingSet U} [Subsingleton A] (X : Prespectrum A) :
    Prespectrum.IsSpectrum X := by
  intro V W h
  obtain rfl : V = W := Subsingleton.elim V W
  let e : X.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
    { toFun := X.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => X.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (X.structureMap_infty V V h _).trans φ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact X.structureMap_self V _)
      continuous_toFun := (X.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

/-- The prespectrum with every level the based space `(Z, z₀)`, `i_{V,W}(z, a) = z` for
`a ≠ ∞`. -/
def pointedPre (A : IndexingSet U) [Subsingleton A] {Z : Type} [TopologicalSpace Z]
    (z₀ : Z) : Prespectrum.{_, 0} A where
  space _ := Z
  base _ := z₀
  structureMap V W _ := ⟨fun p => p.2.elim z₀ fun _ => p.1,
    continuous_prod_of_discrete_right.2 fun a => by
      induction a using OnePoint.rec with
      | infty => exact continuous_const
      | coe _ => exact continuous_id⟩
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The spectrum with every level the based space `(Z, z₀)`. -/
def pointedSpectrum (A : IndexingSet U) [Subsingleton A] {Z : Type} [TopologicalSpace Z]
    (z₀ : Z) : Spectrum.{_, 0} A :=
  ⟨pointedPre A z₀, isSpectrum_of_subsingleton _⟩

section Smash

variable {Z : Type} [TopologicalSpace Z] (z₀ : Z) {X : Type} [TopologicalSpace X] (x₀ : X)

/-- A point of `Z × X` on the wedge `Z × {x₀} ∪ {z₀} × X`. -/
def IsWedge (p : Z × X) : Prop := p.1 = z₀ ∨ p.2 = x₀

/-- The relation collapsing the wedge to a point. -/
def smashSetoid : Setoid (Z × X) where
  r p q := p = q ∨ (IsWedge z₀ x₀ p ∧ IsWedge z₀ x₀ q)
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun
        | .inl h => .inl h.symm
        | .inr h => .inr ⟨h.2, h.1⟩
      trans := fun
        | .inl rfl, h => h
        | h, .inl rfl => h
        | .inr h₁, .inr h₂ => .inr ⟨h₁.1, h₂.2⟩ }

/-- The smash product `Z ∧ X = Z × X / (Z ∨ X)`, with the quotient topology. -/
abbrev SmashSpace : Type := Quotient (smashSetoid z₀ x₀)

/-- The class of `(z, x)` in `Z ∧ X`. -/
def smashMk (p : Z × X) : SmashSpace z₀ x₀ := Quotient.mk _ p

omit [TopologicalSpace Z] [TopologicalSpace X] in
theorem smashMk_wedge {p q : Z × X} (hp : IsWedge z₀ x₀ p) (hq : IsWedge z₀ x₀ q) :
    smashMk z₀ x₀ p = smashMk z₀ x₀ q :=
  Quotient.sound (.inr ⟨hp, hq⟩)

/-- `E ∧ X` for the spectrum `E` with level `(Z, z₀)`: the spectrum with level `Z ∧ X`, the
unit `η` being the quotient map `Z × X → Z ∧ X`. -/
def smashOfPointed (A : IndexingSet U) [Subsingleton A] :
    SmashWithSpace (pointedSpectrum A z₀) x₀ where
  spectrum := pointedSpectrum A (smashMk z₀ x₀ (z₀, x₀))
  unit :=
    { map := fun _ => ⟨smashMk z₀ x₀, continuous_quotient_mk'⟩
      map_base_left := fun _ _ => smashMk_wedge z₀ x₀ (.inl rfl) (.inl rfl)
      map_base_right := fun _ _ => smashMk_wedge z₀ x₀ (.inr rfl) (.inl rfl)
      map_structureMap := fun V W h p x => by
        obtain ⟨z, a⟩ := p
        induction a using OnePoint.rec with
        | infty => exact smashMk_wedge z₀ x₀ (.inl rfl) (.inl rfl)
        | coe _ => rfl }
  universal Y g := by
    have resp : ∀ V (p q : Z × X), smashSetoid z₀ x₀ p q → g.map V p = g.map V q := by
      have hw : ∀ V (p : Z × X), IsWedge z₀ x₀ p → g.map V p = Y.obj.base V := by
        rintro V ⟨z, x⟩ (h | h)
        · exact (congrArg (fun z => g.map V (z, x)) h).trans (g.map_base_left V x)
        · exact (congrArg (fun x => g.map V (z, x)) h).trans (g.map_base_right V z)
      rintro V p q (rfl | ⟨hp, hq⟩)
      · rfl
      · exact (hw V p hp).trans (hw V q hq).symm
    let F : Prespectrum.Hom (pointedSpectrum A (smashMk z₀ x₀ (z₀, x₀))).obj Y.obj :=
      { map := fun V => ⟨Quotient.lift (g.map V) (resp V),
          (g.map V).continuous.quotient_lift (resp V)⟩
        map_base := fun V => g.map_base_left V x₀
        map_structureMap := fun V W h p => by
          obtain ⟨q, a⟩ := p
          induction q using Quotient.ind with
          | _ p =>
          obtain ⟨z, x⟩ := p
          induction a using OnePoint.rec with
          | infty =>
            exact (g.map_base_left W x₀).trans (Y.obj.structureMap_infty V W h _).symm
          | coe a => exact g.map_structureMap V W h (z, OnePoint.some a) x }
    refine ⟨ObjectProperty.homMk F, fun V => rfl, fun f hf => ?_⟩
    refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
      ContinuousMap.ext fun q => ?_))
    induction q using Quotient.ind with
    | _ p => exact DFunLike.congr_fun (hf V) p

end Smash

variable {A : IndexingSet U} [Subsingleton A]

theorem le_of_subsingleton (V W : A) : V.1 ≤ W.1 :=
  (congrArg Subtype.val (Subsingleton.elim V W)).le

/-- `Σ^∞_V X` is the spectrum with level `X`, the unit being `η_W(a, x) = x` for `a ≠ ∞`. -/
def shiftDesuspensionOfPointed {X : Type} [TopologicalSpace X] (x₀ : X) (V : A) :
    ShiftDesuspension V x₀ where
  spectrum := pointedSpectrum A x₀
  unit :=
    { map := fun W _ => ⟨fun p => p.1.elim x₀ fun _ => p.2,
        continuous_prod_of_discrete_left.2 fun a => by
          induction a using OnePoint.rec with
          | infty => exact continuous_const
          | coe _ => exact continuous_id⟩
      map_infty := fun _ _ _ => rfl
      map_base := fun _ _ p => by induction p using OnePoint.rec <;> rfl
      map_structureMap := fun _ _ _ _ _ _ _ => rfl }
  universal Y g := by
    have hg : ∀ W h (p : ↥(W.1 ⊓ V.1ᗮ)) x,
        g.map W h (OnePoint.some p, x) = g.map W (le_of_subsingleton V W) (OnePoint.some 0, x) :=
      fun W h p x => by rw [Subsingleton.elim p 0]
    let F : Prespectrum.Hom (pointedSpectrum A x₀).obj Y.obj :=
      { map := fun W => (g.map W (le_of_subsingleton V W)).comp
          ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩
        map_base := fun W => g.map_base W _ _
        map_structureMap := fun W W' h p => by
          obtain ⟨x, a⟩ := p
          induction a using OnePoint.rec with
          | infty => exact (g.map_base W' _ _).trans (Y.obj.structureMap_infty W W' h _).symm
          | coe a =>
            exact (hg W' ((le_of_subsingleton V W).trans h) _ x).symm.trans
              (g.map_structureMap W W' (le_of_subsingleton V W) h 0 a x) }
    refine ⟨ObjectProperty.homMk F, fun W h => ContinuousMap.ext fun q => ?_, fun f hf => ?_⟩
    · obtain ⟨a, x⟩ := q
      induction a using OnePoint.rec with
      | infty => exact (g.map_base W _ _).trans (g.map_infty W h x).symm
      | coe a => exact (hg W h a x).symm
    · refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun W =>
        ContinuousMap.ext fun x => ?_))
      exact DFunLike.congr_fun (hf W (le_of_subsingleton V W)) (OnePoint.some 0, x)

end OneMember

instance : Subsingleton lineIndexing :=
  ⟨fun V W => Subtype.ext (V.2.trans W.2.symm)⟩

/-- The member `ℝ` of `{ℝ}`. -/
def lineTop : lineIndexing := ⟨⊤, rfl⟩

theorem finrank_lineTop : Module.finrank ℝ lineTop.1 = 0 + 1 := by
  rw [show lineTop.1 = ⊤ from rfl, finrank_top, Module.finrank_self]

/-- The non-base point `0` of `S⁰`. -/
abbrev pt0 : Sphere 0 := ((0 : EuclideanSpace ℝ (Fin 0)) : Sphere 0)

/-- The sphere spectrum `S⁻¹ = Σ^∞_ℝ S⁰` over `{ℝ}`: the spectrum with level `S⁰`. -/
def sphereNegOne : IntSphereSpectrum.{0, 0} lineIndexing (Int.negSucc 0) :=
  ⟨⟨(lineTop, 0), finrank_lineTop⟩, shiftDesuspensionOfPointed (∞ : Sphere 0) lineTop⟩

/-- The cone `CS⁻¹ = S⁻¹ ∧ I` (`I` based at `1`): the spectrum with level `S⁰ ∧ I`. -/
def coneNegOne : SmashWithSpace.{0, 0, 0} sphereNegOne.spectrum (1 : I) :=
  smashOfPointed (∞ : Sphere 0) (1 : I) lineIndexing

/-- The datum of the basic cell `S⁻¹ → CS⁻¹` (of dimension `0`). -/
def cellDatum : Σ q : ℤ, Σ S : IntSphereSpectrum.{0, 0} lineIndexing q,
    SmashWithSpace.{0, 0, 0} S.spectrum (1 : I) :=
  ⟨Int.negSucc 0, sphereNegOne, coneNegOne⟩

/-- The level `S⁰ ∧ I` of the cone. -/
abbrev ConeSpace : Type := SmashSpace (∞ : Sphere 0) (1 : I)

/-- The basepoint of `S⁰ ∧ I`. -/
def coneBase : ConeSpace := smashMk (∞ : Sphere 0) (1 : I) (∞, 1)

/-- The zero spectrum `*` over `{ℝ}`. -/
abbrev zeroSp : Spectrum.{0, 0} lineIndexing := unitSpectrum lineIndexing

theorem isZero_zeroSp : IsZero zeroSp := isZero_unitSpectrum lineIndexing

/-- A point of `S⁰ ∧ I` collapsed in `CS⁻¹/S⁻¹`: the basepoint or a point `[x, 0]`. -/
def IsCollapsed (c : ConeSpace) : Prop :=
  c = coneBase ∨ ∃ x : Sphere 0, c = smashMk (∞ : Sphere 0) (1 : I) (x, 0)

/-- The relation collapsing the image of `S⁰` (and the basepoint) to a point. -/
def cofiberSetoid : Setoid ConeSpace where
  r c d := c = d ∨ (IsCollapsed c ∧ IsCollapsed d)
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun
        | .inl h => .inl h.symm
        | .inr h => .inr ⟨h.2, h.1⟩
      trans := fun
        | .inl rfl, h => h
        | h, .inl rfl => h
        | .inr h₁, .inr h₂ => .inr ⟨h₁.1, h₂.2⟩ }

/-- The cofibre `CS⁻¹/S⁻¹` over `{ℝ}`: the spectrum with level `(S⁰ ∧ I)/S⁰`. -/
def sphereCofiber : Spectrum.{0, 0} lineIndexing :=
  pointedSpectrum lineIndexing (Quotient.mk cofiberSetoid coneBase)

/-- The projection `CS⁻¹ → CS⁻¹/S⁻¹`. -/
def coneProj : coneNegOne.spectrum ⟶ sphereCofiber :=
  ObjectProperty.homMk
    { map := fun _ => ⟨Quotient.mk cofiberSetoid, continuous_quotient_mk'⟩
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ p => by
        obtain ⟨c, a⟩ := p
        induction a using OnePoint.rec <;> rfl }

/-- The inclusion `* → CS⁻¹/S⁻¹`. -/
abbrev zeroToCofiber : zeroSp ⟶ sphereCofiber := isZero_zeroSp.to_ sphereCofiber

/-- The map `CS⁻¹/S⁻¹ → Y` induced by a cocone `* → Y ← CS⁻¹` under `* ← S⁻¹ → CS⁻¹`. -/
def cofiberDesc (s : PushoutCocone (isZero_zeroSp.from_ sphereNegOne.spectrum)
    (basicCell cellDatum)) : sphereCofiber ⟶ s.pt :=
  have resp : ∀ V (c d : ConeSpace), cofiberSetoid c d →
      s.inr.hom.map V c = s.inr.hom.map V d := by
    have hc : ∀ V (c : ConeSpace), IsCollapsed c → s.inr.hom.map V c = s.pt.obj.base V := by
      rintro V c (rfl | ⟨x, rfl⟩)
      · exact s.inr.hom.map_base V
      · obtain rfl := Subsingleton.elim V lineTop
        exact (congrArg (fun f => f.hom.map lineTop x) s.condition).symm.trans
          (s.inl.hom.map_base lineTop)
    rintro V c d (rfl | ⟨hc₁, hc₂⟩)
    · rfl
    · exact (hc V c hc₁).trans (hc V d hc₂).symm
  ObjectProperty.homMk
    { map := fun V => ⟨Quotient.lift (s.inr.hom.map V) (resp V),
        (s.inr.hom.map V).continuous.quotient_lift (resp V)⟩
      map_base := fun V => s.inr.hom.map_base V
      map_structureMap := fun V W h p => by
        obtain ⟨q, a⟩ := p
        induction q using Quotient.ind with
        | _ c =>
        induction a using OnePoint.rec with
        | infty => exact (s.inr.hom.map_base W).trans (s.pt.obj.structureMap_infty V W h _).symm
        | coe a => exact s.inr.hom.map_structureMap V W h (c, OnePoint.some a) }

/-- Maps out of `CS⁻¹/S⁻¹` agreeing after the projection `CS⁻¹ → CS⁻¹/S⁻¹` agree. -/
theorem coneProj_hom_ext {Z : Spectrum.{0, 0} lineIndexing} (φ₁ φ₂ : sphereCofiber ⟶ Z)
    (h : coneProj ≫ φ₁ = coneProj ≫ φ₂) : φ₁ = φ₂ := by
  refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
    ContinuousMap.ext fun q => ?_))
  induction q using Quotient.ind with
  | _ c => exact congrArg (fun f => f.hom.map V c) h

/-- `CS⁻¹/S⁻¹` is the strict pushout of `* ← S⁻¹ → CS⁻¹`. -/
theorem isPushout_cofiber :
    IsPushout (isZero_zeroSp.from_ sphereNegOne.spectrum) (basicCell cellDatum)
      zeroToCofiber coneProj := by
  have w : isZero_zeroSp.from_ sphereNegOne.spectrum ≫ zeroToCofiber =
      basicCell cellDatum ≫ coneProj := by
    refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
      ContinuousMap.ext fun x => ?_))
    obtain rfl := Subsingleton.elim V lineTop
    exact (zeroToCofiber.hom.map_base lineTop).trans
      (Quotient.sound (.inr ⟨.inl rfl, .inr ⟨x, rfl⟩⟩))
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w cofiberDesc (fun _ => isZero_zeroSp.eq_of_src _ _)
    (fun _ => ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ =>
      ContinuousMap.ext fun _ => rfl))) fun s m _ hr => coneProj_hom_ext _ _ ?_⟩⟩
  exact hr.trans (ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ =>
    ContinuousMap.ext fun _ => rfl)))

/-- The point `[0, 1/2]` of `S⁰ ∧ I` is not collapsed in `CS⁻¹/S⁻¹`. -/
theorem half_ne_coneBase :
    Quotient.mk cofiberSetoid (smashMk (∞ : Sphere 0) (1 : I) (pt0, ⟨1 / 2, by norm_num,
      by norm_num⟩)) ≠ Quotient.mk cofiberSetoid coneBase := by
  have hw : ¬ IsWedge (∞ : Sphere 0) (1 : I) (pt0, (⟨1 / 2, by norm_num, by norm_num⟩ : I)) := by
    rintro (h | h)
    · exact OnePoint.coe_ne_infty _ h
    · exact absurd (congrArg Subtype.val h) (by norm_num)
  intro h5
  rcases Quotient.exact h5 with hc | ⟨hc | ⟨x, hc⟩, _⟩
  · rcases Quotient.exact hc with hc | ⟨hc, _⟩
    · exact OnePoint.coe_ne_infty _ (congrArg Prod.fst hc)
    · exact hw hc
  · rcases Quotient.exact hc with hc | ⟨hc, _⟩
    · exact OnePoint.coe_ne_infty _ (congrArg Prod.fst hc)
    · exact hw hc
  · rcases Quotient.exact hc with hc | ⟨hc, _⟩
    · exact absurd (congrArg (fun p => (p.2 : ℝ)) hc) (by norm_num)
    · exact hw hc

/-- The projection `CS⁻¹ → CS⁻¹/S⁻¹` does not factor through `*`. -/
theorem comp_zeroToCofiber_ne_coneProj (a : coneNegOne.spectrum ⟶ zeroSp) :
    a ≫ zeroToCofiber ≠ coneProj := fun h =>
  half_ne_coneBase ((congrArg (fun f => f.hom.map lineTop (smashMk (∞ : Sphere 0) (1 : I)
    (pt0, ⟨1 / 2, by norm_num, by norm_num⟩))) h).symm.trans (zeroToCofiber.hom.map_base lineTop))

/-- `CS⁻¹/S⁻¹` is not a zero spectrum. -/
theorem not_isZero_sphereCofiber : ¬ IsZero sphereCofiber := fun h =>
  comp_zeroToCofiber_ne_coneProj (isZero_zeroSp.from_ _) (h.eq_of_tgt _ _)

/-- The stages: `E_n = *` for `n < 0`, `E_n = CS⁻¹/S⁻¹` for `n ≥ 0`. -/
def stageObj : ℤ → Spectrum.{0, 0} lineIndexing
  | .ofNat _ => sphereCofiber
  | .negSucc _ => zeroSp

theorem not_ofNat_le_negSucc (a b : ℕ) : ¬ Int.ofNat a ≤ Int.negSucc b := by
  intro h
  have h₁ := Int.negSucc_lt_zero b
  have h₂ : (0 : ℤ) ≤ Int.ofNat a := Int.natCast_nonneg a
  omega

/-- The inclusions `E_m → E_n`. -/
def stageMap : ∀ m n : ℤ, m ≤ n → (stageObj m ⟶ stageObj n)
  | .ofNat _, .ofNat _, _ => 𝟙 _
  | .negSucc _, .negSucc _, _ => 𝟙 _
  | .negSucc _, .ofNat _, _ => zeroToCofiber
  | .ofNat a, .negSucc b, h => absurd h (not_ofNat_le_negSucc a b)

/-- The filtration `n ↦ E_n`. -/
def stage : ℤ ⥤ Spectrum.{0, 0} lineIndexing where
  obj := stageObj
  map f := stageMap _ _ (leOfHom f)
  map_id n := by cases n <;> rfl
  map_comp {m n l} f g := by
    have hmn := leOfHom f
    have hnl := leOfHom g
    cases m <;> cases n <;> cases l <;>
      first
      | exact absurd hmn (not_ofNat_le_negSucc _ _)
      | exact absurd hnl (not_ofNat_le_negSucc _ _)
      | exact (Category.comp_id _).symm

/-- The inclusions `E_n → E`. -/
def inclApp : ∀ n : ℤ, stage.obj n ⟶ sphereCofiber
  | .ofNat _ => 𝟙 _
  | .negSucc _ => zeroToCofiber

/-- The cocone `E_n → E`. -/
def incl : stage ⟶ (Functor.const ℤ).obj sphereCofiber where
  app := inclApp
  naturality {m n} f := by
    have hmn := leOfHom f
    cases m <;> cases n <;>
      first
      | exact absurd hmn (not_ofNat_le_negSucc _ _)
      | exact (Category.id_comp _).trans (Category.comp_id _).symm
      | exact Category.comp_id _

/-- `E = colim E_n`: the filtration is constant from stage `0` on. -/
def isColimitIncl : IsColimit (Cocone.mk sphereCofiber incl) where
  desc s := s.ι.app 0
  fac s j := by
    cases j with
    | ofNat k =>
      refine (Category.id_comp _).trans ?_
      rw [← s.w (homOfLE (Int.natCast_nonneg k) : (0 : ℤ) ⟶ Int.ofNat k)]
      exact Category.id_comp _
    | negSucc k => exact s.w (homOfLE (Int.negSucc_lt_zero k).le : Int.negSucc k ⟶ 0)
  uniq s m hm := (Category.id_comp m).symm.trans (hm 0)

/-- Attaching the cell `S⁻¹ → CS⁻¹` to `*`, giving `CS⁻¹/S⁻¹`. -/
def attachCell : HomotopicalAlgebra.AttachCells.{0} (basicCell (A := lineIndexing))
    zeroToCofiber where
  ι := PUnit
  π _ := cellDatum
  cofan₁ := Cofan.mk sphereNegOne.spectrum fun _ => 𝟙 _
  cofan₂ := Cofan.mk coneNegOne.spectrum fun _ => 𝟙 _
  isColimit₁ := Cofan.IsColimit.mk _ (fun t => t.inj PUnit.unit)
    (fun _ _ => Category.id_comp _) (fun _ m hm => (Category.id_comp m).symm.trans (hm _))
  isColimit₂ := Cofan.IsColimit.mk _ (fun t => t.inj PUnit.unit)
    (fun _ _ => Category.id_comp _) (fun _ m hm => (Category.id_comp m).symm.trans (hm _))
  m := basicCell cellDatum
  hm _ := (Category.id_comp _).trans (Category.comp_id _).symm
  g₁ := isZero_zeroSp.from_ sphereNegOne.spectrum
  g₂ := coneProj
  isPushout := isPushout_cofiber

/-- The cell structure of `CS⁻¹/S⁻¹` from `*`: the basic cell `S⁻¹ → CS⁻¹` attached in round
`0`. -/
def cellStructure : HomotopicalAlgebra.RelativeCellComplex.{0}
    (fun _ : ℕ => basicCell (A := lineIndexing)) zeroToCofiber :=
  relativeCellComplexOfAttachCells attachCell

theorem isIso_stageMap : ∀ (m n : ℤ) (h : m ≤ n), 0 ≤ m ∨ n < 0 → IsIso (stageMap m n h)
  | .ofNat _, .ofNat _, _, _ => inferInstanceAs (IsIso (𝟙 _))
  | .negSucc _, .negSucc _, _, _ => inferInstanceAs (IsIso (𝟙 _))
  | .negSucc b, .ofNat a, _, h => by
    have h₁ := Int.negSucc_lt_zero b
    have h₂ : (0 : ℤ) ≤ Int.ofNat a := Int.natCast_nonneg a
    omega
  | .ofNat a, .negSucc b, h, _ => absurd h (not_ofNat_le_negSucc a b)

theorem isIso_stage_map (n : ℤ) (hn : n ≠ 0) :
    IsIso (stage.map (homOfLE (by omega : n - 1 ≤ n))) :=
  isIso_stageMap _ _ _ (by omega)

/-- The quotients `E_n/E_{n-1}`: `CS⁻¹/S⁻¹` at `n = 0`, `*` elsewhere. -/
def quotientObj : ℤ → Spectrum.{0, 0} lineIndexing
  | .ofNat 0 => sphereCofiber
  | _ => zeroSp

/-- The projections `E_n → E_n/E_{n-1}`. -/
def projMap : ∀ n : ℤ, stage.obj n ⟶ quotientObj n
  | .ofNat 0 => 𝟙 _
  | .ofNat (_ + 1) => isZero_zeroSp.from_ _
  | .negSucc _ => isZero_zeroSp.from_ _

theorem isQuotient_of_isIso {X Y : Spectrum.{0, 0} lineIndexing} (φ : X ⟶ Y) [IsIso φ]
    (p : Y ⟶ zeroSp) : IsQuotient φ p := by
  have : IsIso (isZero_zeroSp.to_ zeroSp) :=
    ⟨⟨isZero_zeroSp.to_ _, isZero_zeroSp.eq_of_src _ _, isZero_zeroSp.eq_of_src _ _⟩⟩
  exact ⟨zeroSp, isZero_zeroSp, IsPushout.of_horiz_isIso ⟨isZero_zeroSp.eq_of_tgt _ _⟩⟩

/-- The steps `E_{n-1} → E_n`: the cell attached at `n = 0`, isomorphisms elsewhere. -/
def stepComplex : ∀ n : ℤ, HomotopicalAlgebra.RelativeCellComplex.{0}
    (fun _ : ℕ => basicCell (A := lineIndexing)) (stage.map (homOfLE (by omega : n - 1 ≤ n)))
  | .ofNat 0 => relativeCellComplexOfAttachCells attachCell
  | .ofNat (k + 1) =>
    have := isIso_stage_map (Int.ofNat (k + 1)) (Int.natCast_ne_zero.2 k.succ_ne_zero)
    relativeCellComplexOfAttachCells (attachCellsOfIsIso _)
  | .negSucc k =>
    have := isIso_stage_map (Int.negSucc k) (Int.negSucc_ne_zero k)
    relativeCellComplexOfAttachCells (attachCellsOfIsIso _)

theorem isQuotient_step : ∀ n : ℤ,
    IsQuotient (stage.map (homOfLE (by omega : n - 1 ≤ n))) (projMap n)
  | .ofNat 0 => by
    have hZ : IsZero (stage.obj (Int.ofNat 0 - 1)) := isZero_zeroSp
    have : IsIso (isZero_zeroSp.from_ (stage.obj (Int.ofNat 0 - 1))) :=
      ⟨⟨isZero_zeroSp.to_ _, hZ.eq_of_src _ _, isZero_zeroSp.eq_of_src _ _⟩⟩
    have : IsIso (projMap (Int.ofNat 0)) := inferInstanceAs (IsIso (𝟙 _))
    exact ⟨zeroSp, isZero_zeroSp, IsPushout.of_vert_isIso ⟨hZ.eq_of_src _ _⟩⟩
  | .ofNat (k + 1) =>
    have := isIso_stage_map (Int.ofNat (k + 1)) (Int.natCast_ne_zero.2 k.succ_ne_zero)
    isQuotient_of_isIso _ _
  | .negSucc k =>
    have := isIso_stage_map (Int.negSucc k) (Int.negSucc_ne_zero k)
    isQuotient_of_isIso _ _

/-- The one cell of `cellStructure`, attached in round `0`. -/
def theCell : cellStructure.Cells := ⟨0, not_isMax 0, PUnit.unit⟩

theorem mem_stage_cell (γ : cellStructure.Cells) :
    ∃ n₀ : ℤ, ∀ n : ℤ, (∃ a, a ≫ incl.app n = γ.ι) ↔ n₀ ≤ n := by
  rcases γ with ⟨(_ | j), hj, c⟩
  · refine ⟨0, fun n => ?_⟩
    change (∃ a : coneNegOne.spectrum ⟶ _, a ≫ incl.app n = (𝟙 _ ≫ coneProj) ≫ 𝟙 _) ↔ 0 ≤ n
    rw [Category.id_comp, Category.comp_id]
    cases n with
    | ofNat k => exact iff_of_true ⟨coneProj, Category.comp_id _⟩ (Int.natCast_nonneg k)
    | negSucc k =>
      refine iff_of_false (fun ⟨a, ha⟩ => comp_zeroToCofiber_ne_coneProj a ha) fun h => ?_
      have := Int.negSucc_lt_zero k
      omega
  · exact PEmpty.elim c

/-- The CW filtration of `CS⁻¹/S⁻¹` over `{ℝ}` with one `0`-cell: `E_n = *` for `n < 0` and
`E_n = CS⁻¹/S⁻¹` for `n ≥ 0`, the basic cell `S⁻¹ → CS⁻¹` attached at stage `0`. -/
def cw : CWFiltration sphereCofiber where
  zero := zeroSp
  isZero_zero := isZero_zeroSp
  cells := cellStructure
  stage := stage
  incl := incl
  isColimit := isColimitIncl
  mono_incl
    | .ofNat _ => inferInstanceAs (Mono (𝟙 _))
    | .negSucc _ => isZero_zeroSp.mono _
  mem_stage := mem_stage_cell
  hom_ext n _ φ₁ φ₂ h := by
    cases n with
    | ofNat k =>
      refine coneProj_hom_ext φ₁ φ₂ (h theCell coneProj ?_)
      change coneProj ≫ 𝟙 _ = (𝟙 _ ≫ coneProj) ≫ 𝟙 _
      rw [Category.id_comp]
    | negSucc k => exact isZero_zeroSp.eq_of_src _ _
  step := stepComplex
  quotient := quotientObj
  proj := projMap
  isQuotient := isQuotient_step

theorem isZero_cw_quotient (n : ℤ) (hn : n ≠ 0) : IsZero (cw.quotient n) := by
  rcases n with (_ | n) | n
  · exact absurd rfl hn
  · exact isZero_zeroSp
  · exact isZero_zeroSp

/-- The one cell `S⁻¹ → CS⁻¹` of the model lies in stage `n` exactly for `0 ≤ n`. -/
theorem cw_mem_stage_iff (γ : cw.cells.Cells) (n : ℤ) :
    (∃ a, a ≫ cw.incl.app n = γ.ι) ↔ γ.i.1 + 1 ≤ n := by
  rcases γ with ⟨(_ | j), hj, c⟩
  · change (∃ a : coneNegOne.spectrum ⟶ _, a ≫ incl.app n = (𝟙 _ ≫ coneProj) ≫ 𝟙 _) ↔
      Int.negSucc 0 + 1 ≤ n
    rw [Category.id_comp, Category.comp_id, show Int.negSucc 0 + 1 = 0 from rfl]
    cases n with
    | ofNat k => exact iff_of_true ⟨coneProj, Category.comp_id _⟩ (Int.natCast_nonneg k)
    | negSucc k =>
      refine iff_of_false (fun ⟨a, ha⟩ => comp_zeroToCofiber_ne_coneProj a ha) fun h => ?_
      have := Int.negSucc_lt_zero k
      omega
  · exact PEmpty.elim c

/-- The one cell `S⁻¹ → CS⁻¹` of the model is attached to `* = E^{-1}`: its attaching map
`S⁻¹ → CS⁻¹ → CS⁻¹/S⁻¹` factors through the zero spectrum, which is stage `-1`. -/
theorem cw_attach_factors (γ : cw.cells.Cells) :
    ∃ a, a ≫ cw.incl.app γ.i.1 = basicCell γ.i ≫ γ.ι := by
  rcases γ with ⟨(_ | j), hj, c⟩
  · refine ⟨isZero_zeroSp.from_ sphereNegOne.spectrum, ?_⟩
    change isZero_zeroSp.from_ sphereNegOne.spectrum ≫ zeroToCofiber =
      basicCell cellDatum ≫ (𝟙 coneNegOne.spectrum ≫ coneProj) ≫ 𝟙 sphereCofiber
    exact isPushout_cofiber.w.trans (congrArg (basicCell cellDatum ≫ ·)
      ((Category.comp_id _).trans (Category.id_comp _)).symm)
  · exact PEmpty.elim c

end CoordinateFree.Spectrum.CWModel

end
