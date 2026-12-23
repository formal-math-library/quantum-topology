import Canon.AlgebraicTopology.Spectrum.SpaceAction
import Canon.AlgebraicTopology.Spectrum.SpaceAction.Sanity

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.SpaceAction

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

/-- Over a one-member indexing set every prespectrum is a spectrum: `S^{V-V} = S⁰`, and
`î_{V,V}` is inverted by evaluation at `0 ∈ S⁰`. -/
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

variable {A : IndexingSet U} [Subsingleton A]

/-- The prespectrum with every level the based space `(Z, z₀)`, `i_{V,W}(z, a) = z` for
`a ≠ ∞`. -/
def pointedPre (A : IndexingSet U) [Subsingleton A] {Z : Type*} [TopologicalSpace Z]
    (z₀ : Z) : Prespectrum A where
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
def pointedSpectrum (A : IndexingSet U) [Subsingleton A] {Z : Type*} [TopologicalSpace Z]
    (z₀ : Z) : Spectrum A :=
  ⟨pointedPre A z₀, isSpectrum_of_subsingleton _⟩

section Smash

variable {Z : Type*} [TopologicalSpace Z] (z₀ : Z) {X : Type*} [TopologicalSpace X] (x₀ : X)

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
abbrev SmashSpace : Type _ := Quotient (smashSetoid z₀ x₀)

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

section ShiftDesuspension

variable {X : Type*} [TopologicalSpace X] (x₀ : X)

theorem le_of_subsingleton (V W : A) : V.1 ≤ W.1 :=
  (congrArg Subtype.val (Subsingleton.elim V W)).le

/-- `Σ^∞_V X` is the spectrum with level `X`, the unit being `η_W(a, x) = x` for `a ≠ ∞`. -/
def shiftDesuspensionOfPointed (V : A) : ShiftDesuspension V x₀ where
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

end ShiftDesuspension

end OneMember

/-- The indexing set `{ℝ}` in `U = ℝ`. -/
def lineIndexing : IndexingSet ℝ where
  carrier := {⊤}
  finiteDimensional_of_mem _ _ := inferInstance
  exists_le _ _ := ⟨⊤, rfl, le_top⟩

instance : Subsingleton lineIndexing :=
  ⟨fun V W => Subtype.ext (V.2.trans W.2.symm)⟩

/-- The member `ℝ` of `{ℝ}`. -/
def lineTop : lineIndexing := ⟨⊤, rfl⟩

/-- The spectrum over `{ℝ}` with level the circle `S¹ = ℝ ∪ {∞}`, based at `∞`. -/
def circleSpectrum : Spectrum lineIndexing :=
  pointedSpectrum lineIndexing (∞ : Sphere 1)

/-- The suspension `ΣE = E ∧ S¹` of the spectrum `E` with level `S¹`: the spectrum with level
the smash product `S¹ ∧ S¹ = S¹ × S¹ / (S¹ ∨ S¹)`, with its universal property.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §2, after
Theorem 2.5 (`ΣE = E ∧ S¹`). -/
def circleSuspension : SmashWithSpace circleSpectrum (∞ : Sphere 1) :=
  smashOfPointed (∞ : Sphere 1) (∞ : Sphere 1) lineIndexing

/-- The unit `(E ∧ S¹)_pre → E ∧ S¹`, levelwise the quotient map `S¹ × S¹ → S¹ ∧ S¹`, of the
suspension of the spectrum with level `S¹`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Examples 1.1 and
the paragraph after; Schwede, Global homotopy theory, arXiv:1802.09382. -/
def circleSmashUnit :
    SpacePairingHom circleSpectrum.obj (∞ : Sphere 1) circleSuspension.spectrum.obj :=
  circleSuspension.unit

/-- The shift desuspension `Σ^∞_ℝ S¹` over `{ℝ}`, with its universal property (left adjoint to
evaluation at `ℝ`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Examples 1.1
and the paragraph after. -/
def circleShiftDesuspension : ShiftDesuspension lineTop (∞ : Sphere 1) :=
  shiftDesuspensionOfPointed (∞ : Sphere 1) lineTop

/-- The unit `(Σ^∞_ℝ S¹)_pre → Σ^∞_ℝ S¹`, `(a, x) ↦ x` for `a ≠ ∞`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Examples 1.1 and
the paragraph after; Schwede, Global homotopy theory, arXiv:1802.09382. -/
def circleShiftDesuspensionUnit :
    ShiftDesuspensionHom lineTop (∞ : Sphere 1) circleShiftDesuspension.spectrum.obj :=
  circleShiftDesuspension.unit

end HT.Witnesses.AlgebraicTopology.Spectrum.SpaceAction

