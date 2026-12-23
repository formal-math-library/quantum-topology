import Canon.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup.Universal
import Canon.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup.Sanity
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant.Sanity
import Canon.Lemmas.ComplementaryLemmas.CoherentSpectrum.Isometries
import Canon.Lemmas.FoundationalLemmas.SAlgebra.SpherePoints
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

universe w u u' v

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable {G H : Type w} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] {𝒰 : GUniverse G U}

/-- Two `G`-maps out of a mapping cone agreeing on `E'` and on the cone `CE` are equal. -/
theorem GSpectrum.MappingCone.hom_ext {E E' : GSpectrum.{w, u, v} 𝒰} {f : E ⟶ E'}
    (C : GSpectrum.MappingCone f) {Y : GSpectrum.{w, u, v} 𝒰} (φ ψ : C.spectrum ⟶ Y)
    (hi : C.inl ≫ φ = C.inl ≫ ψ) (hc : ∀ V t x, φ.hom.toHom.map V (C.cone.1.map V (t, x)) =
      ψ.hom.toHom.map V (C.cone.1.map V (t, x))) : φ = ψ := by
  have hc0 : Prespectrum.constHom E.obj.toPrespectrum C.spectrum.obj.toPrespectrum ≫
      φ.hom.toHom = Prespectrum.constHom _ _ :=
    Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun _ => φ.hom.toHom.map_base V)
  let H := C.cone.1.postcomp φ.hom.toHom (f' := (f ≫ (C.inl ≫ φ)).hom.toHom) rfl hc0
  have hH : H.IsGHomotopy (X := E.obj) (Y := Y.obj) := fun V k t x => by
    show φ.hom.toHom.map V (C.cone.1.map V (t, E.obj.act V k x)) = _
    rw [C.cone.2]
    exact φ.hom.map_act V k _
  exact (C.universal Y (C.inl ≫ φ) H hH).unique ⟨rfl, fun _ _ _ => rfl⟩
    ⟨hi.symm, fun V t x => (hc V t x).symm⟩

/-- Any two mapping cones of `f` have isomorphic spectra. -/
theorem GSpectrum.MappingCone.nonempty_iso {E E' : GSpectrum.{w, u, v} 𝒰} {f : E ⟶ E'}
    (C C' : GSpectrum.MappingCone f) : Nonempty (C.spectrum ≅ C'.spectrum) := by
  obtain ⟨φ, ⟨hφ, hφc⟩, -⟩ := C.universal C'.spectrum C'.inl C'.cone.1 C'.cone.2
  obtain ⟨ψ, ⟨hψ, hψc⟩, -⟩ := C'.universal C.spectrum C.inl C.cone.1 C.cone.2
  refine ⟨⟨φ, ψ, C.hom_ext _ _ ?_ fun V t x => ?_, C'.hom_ext _ _ ?_ fun V t x => ?_⟩⟩
  · rw [← Category.assoc, hφ, hψ, Category.comp_id]
  · exact (congrArg (ψ.hom.toHom.map V) (hφc V t x)).trans (hψc V t x)
  · rw [← Category.assoc, hψ, hφ, Category.comp_id]
  · exact (congrArg (φ.hom.toHom.map V) (hψc V t x)).trans (hφc V t x)

/-- The mapping cylinder retracts onto `E'`: some `r : Mf → E'` has `r ∘ i = 1`. -/
theorem GSpectrum.MappingCylinder.exists_retraction {E E' : GSpectrum.{w, u, v} 𝒰} {f : E ⟶ E'}
    (M : GSpectrum.MappingCylinder f) : ∃ r : M.spectrum ⟶ E', M.inl ≫ r = 𝟙 E' := by
  let H : Prespectrum.Homotopy (f ≫ 𝟙 E').hom.toHom f.hom.toHom :=
    Prespectrum.Homotopy.stationary f.hom.toHom
  have hH : H.IsGHomotopy (X := E.obj) (Y := E'.obj) := fun V k _ x => f.hom.map_act V k x
  obtain ⟨r, ⟨hr, _⟩, _⟩ := M.universal E' (𝟙 E') f H hH
  exact ⟨r, hr⟩

/-- Two `G`-maps out of a mapping cylinder agreeing on `E'` and on `E ∧ I₊` are equal. -/
theorem GSpectrum.MappingCylinder.hom_ext {E E' : GSpectrum.{w, u, v} 𝒰} {f : E ⟶ E'}
    (M : GSpectrum.MappingCylinder f) {Y : GSpectrum.{w, u, v} 𝒰} (φ ψ : M.spectrum ⟶ Y)
    (hi : M.inl ≫ φ = M.inl ≫ ψ) (hc : ∀ V t x, φ.hom.toHom.map V (M.cyl.1.map V (t, x)) =
      ψ.hom.toHom.map V (M.cyl.1.map V (t, x))) : φ = ψ := by
  let H := M.cyl.1.postcomp φ.hom.toHom (f' := (f ≫ (M.inl ≫ φ)).hom.toHom)
    (g' := (M.inr ≫ φ).hom.toHom) rfl rfl
  have hH : H.IsGHomotopy (X := E.obj) (Y := Y.obj) := fun V k t x => by
    show φ.hom.toHom.map V (M.cyl.1.map V (t, E.obj.act V k x)) = _
    rw [M.cyl.2]
    exact φ.hom.map_act V k _
  exact (M.universal Y (M.inl ≫ φ) (M.inr ≫ φ) H hH).unique ⟨rfl, fun _ _ _ => rfl⟩
    ⟨hi.symm, fun V t x => (hc V t x).symm⟩

/-- Any two mapping cylinders of `f` are isomorphic by a unique isomorphism under `E'` and
`E ∧ I₊`. -/
theorem GSpectrum.MappingCylinder.existsUnique_iso {E E' : GSpectrum.{w, u, v} 𝒰} {f : E ⟶ E'}
    (M M' : GSpectrum.MappingCylinder f) : ∃! e : M.spectrum ≅ M'.spectrum,
      M.inl ≫ e.hom = M'.inl ∧ ∀ V t x, e.hom.hom.toHom.map V (M.cyl.1.map V (t, x)) =
        M'.cyl.1.map V (t, x) := by
  obtain ⟨φ, ⟨hφ, hφc⟩, -⟩ := M.universal M'.spectrum M'.inl M'.inr M'.cyl.1 M'.cyl.2
  obtain ⟨ψ, ⟨hψ, hψc⟩, -⟩ := M'.universal M.spectrum M.inl M.inr M.cyl.1 M.cyl.2
  refine ⟨⟨φ, ψ, M.hom_ext _ _ ?_ fun V t x => ?_, M'.hom_ext _ _ ?_ fun V t x => ?_⟩,
    ⟨hφ, hφc⟩, fun e he => Iso.ext (M.hom_ext _ _ (he.1.trans hφ.symm)
      fun V t x => (he.2 V t x).trans (hφc V t x).symm)⟩
  · rw [← Category.assoc, hφ, hψ, Category.comp_id]
  · exact (congrArg (ψ.hom.toHom.map V) (hφc V t x)).trans (hψc V t x)
  · rw [← Category.assoc, hψ, hφ, Category.comp_id]
  · exact (congrArg (φ.hom.toHom.map V) (hψc V t x)).trans (hφc V t x)

section ChangeOfGroup

variable {G₁ G₂ : Type w} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  {𝒰₁ : GUniverse G₁ U} {𝒰₂ : GUniverse G₂ U'}

omit [TopologicalSpace H] in
/-- Maps out of a left change-of-group object are determined by their composites with the unit. -/
theorem ChangeOfGroupLeft.hom_ext {β₁ : H →* G₁} {β₂ : H →* G₂} {j : U →ₗᵢ[ℝ] U'}
    {hj : ∀ h u, j (𝒰₁.act (β₁ h) u) = 𝒰₂.act (β₂ h) (j u)} {X : GSpectrum.{w, u, v} 𝒰₁}
    (L : ChangeOfGroupLeft β₁ β₂ j hj X) {Y : GSpectrum.{w, u', v} 𝒰₂} (φ ψ : L.spectrum ⟶ Y)
    (h : ∀ V W hW p, φ.hom.toHom.map W (L.unit.map V W hW p) =
      ψ.hom.toHom.map W (L.unit.map V W hW p)) : φ = ψ :=
  (L.universal Y (L.unit.postcomp φ)).unique (fun _ _ _ _ => rfl)
    (fun V W hW p => (h V W hW p).symm)

omit [TopologicalSpace H] in
/-- Two maps along `j` with the same levels are equal. -/
theorem ChangeOfGroupSanity.changeOfGroupHom_ext_of_map {β₁ : H →* G₁} {β₂ : H →* G₂}
    {j : U →ₗᵢ[ℝ] U'} {X : GPrespectrum.{w, u, v} 𝒰₁} {Y : GPrespectrum.{w, u', v} 𝒰₂}
    {k k' : ChangeOfGroupHom β₁ β₂ j X Y} (h : ∀ V W hW p, k.map V W hW p = k'.map V W hW p) :
    k = k' := by
  rcases k with ⟨⟨m⟩⟩
  rcases k' with ⟨⟨m'⟩⟩
  obtain rfl : m = m' :=
    funext fun V => funext fun W => funext fun hW => ContinuousMap.ext (h V W hW)
  rfl

omit [TopologicalSpace H] in
/-- Maps `α^# X → Y` of `G₂`-spectra are the same as maps `X → Y` along `j`: composing with the
unit is a bijection. -/
theorem ChangeOfGroupLeft.bijective_postcomp {β₁ : H →* G₁} {β₂ : H →* G₂}
    {j : U →ₗᵢ[ℝ] U'} {hj : ∀ h u, j (𝒰₁.act (β₁ h) u) = 𝒰₂.act (β₂ h) (j u)}
    {X : GSpectrum.{w, u, v} 𝒰₁} (L : ChangeOfGroupLeft β₁ β₂ j hj X)
    (Y : GSpectrum.{w, u', v} 𝒰₂) :
    Function.Bijective fun φ : L.spectrum ⟶ Y => L.unit.postcomp φ := by
  refine ⟨fun φ ψ h => L.hom_ext φ ψ fun V W hW p =>
    congrArg (fun k : ChangeOfGroupHom β₁ β₂ j X.obj Y.obj => k.map V W hW p) h, fun k => ?_⟩
  obtain ⟨φ, hφ, -⟩ := L.universal Y k
  exact ⟨φ, ChangeOfGroupSanity.changeOfGroupHom_ext_of_map hφ⟩

omit [TopologicalSpace H] in
/-- Maps into a right change-of-group object are determined by their composites with the counit. -/
theorem ChangeOfGroupRight.hom_ext {β₁ : H →* G₁} {β₂ : H →* G₂} {j : U →ₗᵢ[ℝ] U'}
    {hj : ∀ h u, j (𝒰₁.act (β₁ h) u) = 𝒰₂.act (β₂ h) (j u)} {Y : GSpectrum.{w, u', v} 𝒰₂}
    (R : ChangeOfGroupRight β₁ β₂ j hj Y) {X : GSpectrum.{w, u, v} 𝒰₁} (f g : X ⟶ R.spectrum)
    (h : ∀ V W hW x a, R.counit.map V W hW (f.hom.toHom.map V x, a) =
      R.counit.map V W hW (g.hom.toHom.map V x, a)) : f = g :=
  (R.universal X (R.counit.precomp f)).unique (fun _ _ _ _ => rfl)
    (fun V W hW p => (h V W hW p.1 p.2).symm)

omit [TopologicalSpace H] in
/-- Maps `X → α_# Y` of `G₁`-spectra are the same as maps `X → Y` along `j`: composing with the
counit is a bijection. -/
theorem ChangeOfGroupRight.bijective_precomp {β₁ : H →* G₁} {β₂ : H →* G₂}
    {j : U →ₗᵢ[ℝ] U'} {hj : ∀ h u, j (𝒰₁.act (β₁ h) u) = 𝒰₂.act (β₂ h) (j u)}
    {Y : GSpectrum.{w, u', v} 𝒰₂} (R : ChangeOfGroupRight β₁ β₂ j hj Y)
    (X : GSpectrum.{w, u, v} 𝒰₁) :
    Function.Bijective fun f : X ⟶ R.spectrum => R.counit.precomp f := by
  refine ⟨fun f g h => R.hom_ext f g fun V W hW x a =>
    congrArg (fun k : ChangeOfGroupHom β₁ β₂ j X.obj Y.obj => k.map V W hW (x, a)) h, fun k => ?_⟩
  obtain ⟨f, hf, -⟩ := R.universal X k
  exact ⟨f, ChangeOfGroupSanity.changeOfGroupHom_ext_of_map hf⟩

omit [TopologicalSpace H] in
/-- In a homotopy along a path `γ` of isometries each point of `X_V` runs through a path of `Y_W`,
if `W` contains all images `γ_t(V)`. -/
theorem _root_.ComplementaryLemmas.ChangeOfGroupPath.continuous_point {β₁ : H →* G₁} {β₂ : H →* G₂}
    {γ : C(unitInterval, LinearIsometrySpace U U')} {X : GPrespectrum.{w, u, v} 𝒰₁}
    {Y : GPrespectrum.{w, u', v} 𝒰₂} (F : ComplementaryLemmas.ChangeOfGroupPath β₁ β₂ γ X Y)
    (V : 𝒰₁.indexingSet) (W : 𝒰₂.indexingSet)
    (h : ∀ t, V.1.map (γ t).toLinearIsometry.toLinearMap ≤ W.1) (x : X.space V) :
    Continuous fun t => (F.hom t).map V W (h t) (x, .some 0) := by
  have hs : Continuous fun t : unitInterval => (OnePoint.some
      (⟨(t, 0), Set.mem_univ t, zero_mem _⟩ : {p : unitInterval × W.1 // p.1 ∈ Set.univ ∧
        (p.2 : U') ∈ (V.1.map (γ p.1).toLinearIsometry.toLinearMap)ᗮ}), x) :=
    (OnePoint.continuous_coe.comp
      ((continuous_id.prodMk continuous_const).subtype_mk _)).prodMk continuous_const
  exact (F.continuous_thom Set.univ isCompact_univ V W fun t _ => h t).comp hs

/-- `1^# X = X` along `(1, 1, LinearIsometry.id)`, the unit being the structure maps and
the factorisation of `k` being `x ↦ k(x, 0)`. -/
def ChangeOfGroupLeft.ofId (X : GSpectrum.{w, u, v} 𝒰) :
    ChangeOfGroupLeft (MonoidHom.id G) (MonoidHom.id G) LinearIsometry.id (fun _ _ => rfl) X where
  spectrum := X
  unit := ChangeOfGroupHom.ofStructureMaps X.obj _ _ fun _ => rfl
  universal Y k := by
    refine ⟨k.toGHom, fun V W h p => ?_, fun ψ hψ => ?_⟩
    · have hV := map_eq_self_of_forall_eq (j := LinearIsometry.id) (fun _ => rfl) V.1
      obtain ⟨x, a⟩ := p
      induction a using OnePoint.rec with
      | infty =>
        exact (congrArg (k.toGHom.hom.toHom.map W)
          (X.obj.structureMap_infty V W (hV.ge.trans h) x)).trans
            ((k.toGHom.hom.toHom.map_base W).trans (k.map_infty V W h x).symm)
      | coe a =>
        exact k.map_left V W W (hV.ge.trans h) _ x
          ⟨a, mem_complement_of_forall_eq (fun _ => rfl) V.1 W.1 a⟩ 0 a (add_zero _).symm
    · refine ObjectProperty.hom_ext _ (GPrespectrum.Hom.ext (Prespectrum.Hom.ext
        (funext fun V => ContinuousMap.ext fun x => ?_)))
      have hV := map_eq_self_of_forall_eq (j := LinearIsometry.id) (fun _ => rfl) V.1
      have h0 : ψ.hom.toHom.map V (X.obj.structureMap V V le_rfl (x, .some 0)) =
          k.map V V hV.le (x, .some 0) := hψ V V hV.le (x, .some 0)
      rw [X.obj.structureMap_self] at h0
      exact h0

/-- `1_# Y = Y` along `(1, 1, LinearIsometry.id)`, the counit being the structure maps and
the factorisation of `k` being `x ↦ k(x, 0)`. -/
def ChangeOfGroupRight.ofId (Y : GSpectrum.{w, u, v} 𝒰) :
    ChangeOfGroupRight (MonoidHom.id G) (MonoidHom.id G) LinearIsometry.id (fun _ _ => rfl) Y where
  spectrum := Y
  counit := ChangeOfGroupHom.ofStructureMaps Y.obj _ _ fun _ => rfl
  universal X k := by
    refine ⟨k.toGHom, fun V W h p => ?_, fun f hf => ?_⟩
    · have hV := map_eq_self_of_forall_eq (j := LinearIsometry.id) (fun _ => rfl) V.1
      obtain ⟨x, a⟩ := p
      induction a using OnePoint.rec with
      | infty =>
        exact (Y.obj.structureMap_infty V W (hV.ge.trans h) _).trans (k.map_infty V W h x).symm
      | coe a =>
        exact k.map_right V V W hV.le (hV.ge.trans h) x 0
          ⟨a, mem_complement_of_forall_eq (fun _ => rfl) V.1 W.1 a⟩ a (zero_add _).symm
    · refine ObjectProperty.hom_ext _ (GPrespectrum.Hom.ext (Prespectrum.Hom.ext
        (funext fun V => ContinuousMap.ext fun x => ?_)))
      have hV := map_eq_self_of_forall_eq (j := LinearIsometry.id) (fun _ => rfl) V.1
      have h0 : Y.obj.structureMap V V le_rfl (f.hom.toHom.map V x, .some 0) =
          k.map V V hV.le (x, .some 0) := hf V V hV.le (x, .some 0)
      rw [Y.obj.structureMap_self] at h0
      exact h0

/-- `1^# = 1`: every `G`-spectrum `X`, with its structure maps as unit, is the left change of group
of `X` along `(1, 1, LinearIsometry.id)`. -/
theorem ChangeOfGroupLeft.exists_spectrum_eq_id (X : GSpectrum.{w, u, v} 𝒰) :
    ∃ L : ChangeOfGroupLeft (MonoidHom.id G) (MonoidHom.id G) LinearIsometry.id (fun _ _ => rfl) X,
      L.spectrum = X :=
  ⟨ChangeOfGroupLeft.ofId X, rfl⟩

/-- `1_# = 1`: every `G`-spectrum `Y`, with its structure maps as counit, is the right change of
group of `Y` along `(1, 1, LinearIsometry.id)`. -/
theorem ChangeOfGroupRight.exists_spectrum_eq_id (Y : GSpectrum.{w, u, v} 𝒰) :
    ∃ R : ChangeOfGroupRight (MonoidHom.id G) (MonoidHom.id G) LinearIsometry.id (fun _ _ => rfl) Y,
      R.spectrum = Y :=
  ⟨ChangeOfGroupRight.ofId Y, rfl⟩

/-- Induction along `ι = 1` is the identity: `G₊ ∧_G D = D`. -/
theorem GSpectrum.Induction.exists_spectrum_eq_id (D : GSpectrum.{w, u, v} 𝒰) :
    ∃ I : GSpectrum.Induction (MonoidHom.id G) (fun _ _ => rfl) D, I.spectrum = D :=
  ⟨ChangeOfGroupLeft.ofId D, rfl⟩

/-- Coinduction along `ι = 1` is the identity: `F_G(G₊, D) = D`. -/
theorem GSpectrum.Coinduction.exists_spectrum_eq_id (D : GSpectrum.{w, u, v} 𝒰) :
    ∃ I : GSpectrum.Coinduction (MonoidHom.id G) (fun _ _ => rfl) D, I.spectrum = D :=
  ⟨ChangeOfGroupRight.ofId D, rfl⟩

end ChangeOfGroup

section Coherent

variable {ι : Type*} {Γ : ι → Type w} [∀ i, Group (Γ i)] [∀ i, TopologicalSpace (Γ i)]
  {Ū : ι → Type u} [∀ i, NormedAddCommGroup (Ū i)] [∀ i, InnerProductSpace ℝ (Ū i)]
  (𝔘 : CoherentUniverses Γ Ū)

variable {𝔘} {𝔦 : InclusionClass Γ}

/-- In a `𝒢`-spectrum, `ζ_1 : E_i → E_i` is the identity at each level: `ζ_1(x, 0) = x`. -/
theorem CoherentSpectrum.zeta_id_zero (E : CoherentSpectrum.{w, u, v} 𝔘 𝔦) (i : ι)
    (V : (𝔘.gUniverse i).indexingSet)
    (h : V.1.map (𝔘.iso i i (MonoidHom.id _)).toLinearMap ≤ V.1) (x : (E.spectrum i).obj.space V) :
    (E.zeta i i _ (𝔘.id_mem i)).map V V h (x, .some 0) = x :=
  (E.zeta_id i V V h le_rfl x 0 0 rfl).trans ((E.spectrum i).obj.structureMap_self V x)

end Coherent

section CoherentUnit

variable {Γ : Type w} [Group Γ] [TopologicalSpace Γ] {Ū : Type u} [NormedAddCommGroup Ū]
  [InnerProductSpace ℝ Ū] {𝔘 : CoherentUniverses (fun _ : Unit => Γ) fun _ => Ū}

/-- On a one-object `𝒢` whose only morphism is the identity, every `Γ`-spectrum `E` is a
`𝒢`-spectrum, for every class of inclusions, with `ζ_1` the structure maps: `ζ_1 ∘ ζ_1 = ζ_1` is
`i_{W,W'} ∘ i_{V,W} = i_{V,W'}` and `ζ_1` is an equivalence because `x ↦ i(x, 0) = x`. -/
theorem CoherentSpectrum.exists_spectrum_eq_of_hom_eq_id (𝔦 : InclusionClass fun _ : Unit => Γ)
    (h𝔘 : ∀ α ∈ 𝔘.hom () (), α = MonoidHom.id Γ) (E : GSpectrum.{w, u, v} (𝔘.gUniverse ())) :
    ∃ C : CoherentSpectrum.{w, u, v} 𝔘 𝔦, C.spectrum () = E :=
  ⟨{ spectrum _ := E
     zeta i k α hα :=
      { toIsometryHom := IsometryHom.ofStructureMaps E.obj.toPrespectrum _
          (CoherentUniverses.iso_apply_of_hom_eq_id h𝔘 i k α hα)
        map_act := fun h V W _ x _ _ hb => by
          rw [IsometryHom.ofStructureMaps_map_some, IsometryHom.ofStructureMaps_map_some,
            DFunLike.congr_fun (h𝔘 α hα) h]
          exact E.obj.structureMap_act V W _ h x _ _ hb }
     zeta_id _ V W _ _ x a b hab :=
      congrArg (fun y => E.obj.structureMap V W _ (x, .some y)) (Subtype.ext hab)
     zeta_comp i k l α δ hα hδ := by
      have hj := CoherentUniverses.iso_apply_of_hom_eq_id h𝔘
      refine ComplementaryLemmas.exists_changeOfGroupPath_of_strict 𝔘 hα hδ
        (LinearIsometry.ext fun u => ?_) _ _ _ fun V W W' _ _ _ x a b c hc => ?_
      · exact (hj i l _ (𝔘.comp_mem i k l α δ hα hδ) u).trans
          ((hj i k δ hδ _).trans (hj k l α hα u)).symm
      · exact Eq.symm ((E.obj.structureMap_trans V W W' _ _ x _ _).trans
          (congrArg (fun y => E.obj.structureMap V W' _ (x, .some y)) (Subtype.ext (by
            show (a : Ū) + b = c
            rw [hc, hj i k δ hδ]))))
     isEquivalence i k α hα _ := by
      cases i; cases k
      obtain rfl := h𝔘 α hα
      exact ChangeOfGroupHom.isEquivalence_of_map_zero _
        (CoherentUniverses.iso_apply_of_hom_eq_id h𝔘 () () _ (𝔘.id_mem ()))
        fun V _ x => E.obj.structureMap_self V x }, rfl⟩

end CoherentUnit

/-- An injective homomorphism need not be an inclusion: for two objects carrying the group `ℤ/2`,
some class of inclusions leaves out the bijection `1 : ℤ/2 → ℤ/2` from the first to the second, so
that a `𝒢`-spectrum over it asks nothing of `ζ` along that isomorphism. -/
theorem InclusionClass.exists_bijective_not_mem :
    ∃ (𝔦 : InclusionClass fun _ : Bool => Multiplicative (ZMod 2))
      (δ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)),
      Function.Bijective δ ∧ δ ∉ 𝔦.mem false true :=
  ⟨{ mem i k := {α | i = k ∧ ∀ x, α x = x}
     injective _ _ _ hα a b hab := by rwa [hα.2 a, hα.2 b] at hab },
    MonoidHom.id _, Function.bijective_id, fun h => Bool.false_ne_true h.1⟩

/-- The trivial homomorphism `ℤ/2 → ℤ/2` is in no class of inclusions: it is not injective. -/
theorem InclusionClass.one_not_mem (𝔦 : InclusionClass fun _ : Unit => Multiplicative (ZMod 2)) :
    (1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) ∉ 𝔦.mem () () := fun h =>
  absurd (𝔦.injective () () 1 h (a₁ := Multiplicative.ofAdd 1) (a₂ := 1) rfl) (by decide)

namespace ChangeOfGroupSanity

/-- The mapping cone of the basepoint inclusion `* → E'` is `E'`, with `i = 1` and the
cone `C* = *` sent to the basepoint. -/
def fromPointMappingCone {𝒰 : GUniverse G U} (E' : GSpectrum.{w, u, v} 𝒰) :
    GSpectrum.MappingCone (fromPointGHom E') where
  spectrum := E'
  inl := 𝟙 E'
  cone := ⟨fromPointHomotopy fun _ => inferInstanceAs (Subsingleton PUnit),
    fun V k _ _ => (E'.obj.act_base V k).symm⟩
  universal _ g H _ := ⟨g, ⟨Category.id_comp g, fun V t _ =>
    (g.hom.toHom.map_base V).trans (H.map_base V t).symm⟩,
    fun φ hφ => (Category.id_comp φ).symm.trans hφ.1⟩

/-- The mapping cylinder of the basepoint inclusion `* → E'` is `E'`, with `i = 1`,
`e₁ = * → E'` and the homotopy `* ∧ I₊ = *` sent to the basepoint. -/
def fromPointMappingCylinder {𝒰 : GUniverse G U} (E' : GSpectrum.{w, u, v} 𝒰) :
    GSpectrum.MappingCylinder (fromPointGHom E') where
  spectrum := E'
  inl := 𝟙 E'
  inr := fromPointGHom E'
  cyl := ⟨fromPointHomotopy fun _ => inferInstanceAs (Subsingleton PUnit),
    fun V k _ _ => (E'.obj.act_base V k).symm⟩
  universal _ g _ H _ := ⟨g, ⟨Category.id_comp g, fun V t _ =>
    (g.hom.toHom.map_base V).trans (H.map_base V t).symm⟩,
    fun φ hφ => (Category.id_comp φ).symm.trans hφ.1⟩

/-- Degenerate: the mapping cone of the identity of the one-point `G`-spectrum, `G` trivial:
the one-point `G`-spectrum. -/
def pointMappingCone :
    GSpectrum.MappingCone (𝟙 (pointGSpectrum.{0, 0, 0} (trivialUniverse Unit))) where
  spectrum := pointGSpectrum _
  inl := 𝟙 _
  cone := ⟨pointHomotopy fun _ => inferInstanceAs (Subsingleton PUnit), fun _ _ _ _ => rfl⟩
  universal Y g H _ := ⟨fromPointGHom Y,
    ⟨by rw [Category.id_comp]; exact (eq_fromPointGHom Y g).symm,
      fun V t _ => (H.map_base V t).symm⟩, fun φ _ => eq_fromPointGHom Y φ⟩

/-- Degenerate: the mapping cylinder of the identity of the one-point `G`-spectrum, `G` trivial:
the one-point `G`-spectrum. -/
def pointMappingCylinder :
    GSpectrum.MappingCylinder (𝟙 (pointGSpectrum.{0, 0, 0} (trivialUniverse Unit))) where
  spectrum := pointGSpectrum _
  inl := 𝟙 _
  inr := 𝟙 _
  cyl := ⟨pointHomotopy fun _ => inferInstanceAs (Subsingleton PUnit), fun _ _ _ _ => rfl⟩
  universal Y g _ H _ := ⟨fromPointGHom Y,
    ⟨by rw [Category.id_comp]; exact (eq_fromPointGHom Y g).symm,
      fun V t _ => (H.map_base V t).symm⟩, fun φ _ => eq_fromPointGHom Y φ⟩

/-- Degenerate: `α^#` of the one-point `G`-spectrum, `G = H` trivial, `α = 1`, `j = 1`. -/
def pointChangeOfGroupLeft : ChangeOfGroupLeft (MonoidHom.id Unit) (MonoidHom.id Unit)
    LinearIsometry.id (fun _ _ => rfl) (pointGSpectrum.{0, 0, 0} (trivialUniverse Unit)) where
  spectrum := pointGSpectrum _
  unit := pointChangeOfGroupHom _ _ _
  universal Y k := ⟨fromPointGHom Y, fun V W h p => (k.map_base V W h p.2).symm,
    fun φ _ => eq_fromPointGHom Y φ⟩

/-- Degenerate: `α_#` of the one-point `G`-spectrum, `G = H` trivial, `α = 1`, `j = 1`. -/
def pointChangeOfGroupRight : ChangeOfGroupRight (MonoidHom.id Unit) (MonoidHom.id Unit)
    LinearIsometry.id (fun _ _ => rfl) (pointGSpectrum.{0, 0, 0} (trivialUniverse Unit)) where
  spectrum := pointGSpectrum _
  counit := pointChangeOfGroupHom _ _ _
  universal X _ := ⟨toPointGHom X, fun _ _ _ _ => rfl, fun f _ => eq_toPointGHom X f⟩

/-- On the one-object family of the trivial group, the one homomorphism is an inclusion. -/
def unitInclusionClass : InclusionClass fun _ : Unit => Unit where
  mem _ _ := Set.univ
  injective _ _ _ _ a b _ := Subsingleton.elim a b

/-- The inclusions of subgroups `S ≤ T` of a group `A`, the maps `Subgroup.inclusion`. -/
def subgroupInclusions (A : Type w) [Group A] : InclusionClass fun S : Subgroup A => ↥S where
  mem S T := {α | ∃ h : S ≤ T, α = Subgroup.inclusion h}
  injective _ _ := by
    rintro _ ⟨h, rfl⟩
    exact Subgroup.inclusion_injective h

/-- Degenerate: the `𝒢`-spectrum of one-point spectra on `unitCoherentUniverses`. -/
def pointCoherentSpectrum :
    CoherentSpectrum.{0, 0, 0} unitCoherentUniverses unitInclusionClass where
  spectrum _ := pointGSpectrum _
  zeta _ _ α _ := pointChangeOfGroupHom α (MonoidHom.id _) _
  zeta_id _ _ _ _ _ _ _ _ _ := rfl
  zeta_comp _ _ _ _ _ hα hδ := ComplementaryLemmas.exists_changeOfGroupPath_of_strict
    unitCoherentUniverses hα hδ rfl _ _ _ fun _ _ _ _ _ _ _ _ _ _ _ => rfl
  isEquivalence _ _ α _ _ := pointChangeOfGroupHom_isEquivalence α (MonoidHom.id _) _

end ChangeOfGroupSanity

section CoherentSphere

open ComplementaryLemmas.CoherentSphere (lev)

/-- The sphere spectrum is a `𝒢`-spectrum over copies of the trivial group, for all isometric
isomorphisms `j_α` between the universes, also where `j_δ ∘ j_α ≠ j_{αδ}`: the vectors `v ∈ V` are
distinct points of its level at `V`, and `ζ_α` takes `v` and `a` to `j_α v + a`. Fails if
`ζ_δ ∘ ζ_α` and `ζ_{αδ}` are asked to be equal. -/
theorem _root_.ComplementaryLemmas.exists_coherentSpectrum_sphere {ι U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (𝔘 : CoherentUniverses (fun _ : ι => Unit) fun _ => U)
    (𝔦 : InclusionClass fun _ : ι => Unit)
    (h𝔘 : ∀ i k, ∀ α ∈ 𝔘.hom i k, Function.Surjective (𝔘.iso i k α)) :
    ∃ (E : CoherentSpectrum.{0, 0, 0} 𝔘 𝔦)
      (p : ∀ i (V : (𝔘.gUniverse i).indexingSet), V.1 → (E.spectrum i).obj.space V),
      (∀ i V, Function.Injective (p i V)) ∧
        ∀ i k α hα (V : (𝔘.gUniverse k).indexingSet) (W : (𝔘.gUniverse i).indexingSet) h (v : V.1)
          (a : ↥(W.1 ⊓ (V.1.map (𝔘.iso i k α).toLinearMap)ᗮ)) (w : W.1),
          (w : U) = 𝔘.iso i k α v + a → (E.zeta i k α hα).map V W h (p k V v, .some a) = p i W w :=
  let 𝕃 := (FoundationalLemmas.LinearIsometries.nonempty_linearIsometriesMonad U).some
  let S := FoundationalLemmas.SphereLSpectrum.suspensionSphereZero
    (FoundationalLemmas.SphereLSpectrum.allLevels U)
  ⟨ComplementaryLemmas.CoherentSphere.coherent (FoundationalLemmas.SAlgebra.sphereCarrier 𝕃 S) 𝔘 𝔦 h𝔘,
    fun _ V v => S.unit.map (lev V) (.some v, .some 0),
    fun _ V => FoundationalLemmas.SAlgebra.unit_injective S (lev V),
    fun i k α _ V W h v a w hw =>
      ComplementaryLemmas.CoherentSphere.move_unit 𝕃 S ⟨𝔘.iso i k α⟩ (lev V) (lev W) h v a w hw⟩

/-- Where `j_δ ∘ j_α ≠ j_{αδ}`, as for `ChangeOfGroupSanity.rotationCoherentUniverses`, some
`𝒢`-spectrum has `ζ_δ ∘ ζ_α ≠ ζ_{αδ}`, though the two are homotopic: on the sphere spectrum they
move a vector by `j_δ ∘ j_α` and by `j_{αδ}`. -/
theorem _root_.ComplementaryLemmas.exists_coherentSpectrum_zeta_comp_ne {ι U : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (𝔘 : CoherentUniverses (fun _ : ι => Unit) fun _ => U) (𝔦 : InclusionClass fun _ : ι => Unit)
    (h𝔘 : ∀ i k, ∀ α ∈ 𝔘.hom i k, Function.Surjective (𝔘.iso i k α)) {i k l : ι}
    {α δ : Unit →* Unit} (hα : α ∈ 𝔘.hom k l) (hδ : δ ∈ 𝔘.hom i k)
    (hne : 𝔘.iso i l (α.comp δ) ≠ (𝔘.iso i k δ).comp (𝔘.iso k l α)) :
    ∃ (E : CoherentSpectrum.{0, 0, 0} 𝔘 𝔦) (V : (𝔘.gUniverse l).indexingSet)
      (W : (𝔘.gUniverse k).indexingSet) (W' : (𝔘.gUniverse i).indexingSet) (h h' h'' : _)
      (x : (E.spectrum l).obj.space V),
      (E.zeta i k δ hδ).map W W' h' ((E.zeta k l α hα).map V W h (x, .some 0), .some 0) ≠
        (E.zeta i l (α.comp δ) (𝔘.comp_mem i k l α δ hα hδ)).map V W' h'' (x, .some 0) := by
  obtain ⟨E, p, hp, hE⟩ := ComplementaryLemmas.exists_coherentSpectrum_sphere 𝔘 𝔦 h𝔘
  obtain ⟨u, hu⟩ : ∃ u, 𝔘.iso i l (α.comp δ) u ≠ 𝔘.iso i k δ (𝔘.iso k l α u) := by
    by_contra! h
    exact hne (LinearIsometry.ext h)
  have hmem : ∀ (i : ι) (V : Submodule ℝ U), FiniteDimensional ℝ V →
      V ∈ (𝔘.gUniverse i).indexingSet.carrier := fun i V hV =>
    ⟨hV, fun g v hv => (ComplementaryLemmas.CoherentSphere.act_eq (𝔘.gUniverse i) g v).symm ▸ hv⟩
  let V : (𝔘.gUniverse l).indexingSet := ⟨ℝ ∙ u, hmem l _ inferInstance⟩
  let W : (𝔘.gUniverse k).indexingSet := ⟨ℝ ∙ 𝔘.iso k l α u, hmem k _ inferInstance⟩
  let W' : (𝔘.gUniverse i).indexingSet :=
    ⟨(ℝ ∙ 𝔘.iso i l (α.comp δ) u) ⊔ ℝ ∙ 𝔘.iso i k δ (𝔘.iso k l α u), hmem i _ inferInstance⟩
  have hmap : ∀ (j : U →ₗᵢ[ℝ] U) (v : U), (ℝ ∙ v).map j.toLinearMap = ℝ ∙ j v := fun j v =>
    (Submodule.map_span _ _).trans (congrArg _ Set.image_singleton)
  have h : V.1.map (𝔘.iso k l α).toLinearMap ≤ W.1 := (hmap _ _).le
  have h' : W.1.map (𝔘.iso i k δ).toLinearMap ≤ W'.1 := (hmap _ _).le.trans le_sup_right
  have h'' : V.1.map (𝔘.iso i l (α.comp δ)).toLinearMap ≤ W'.1 := (hmap _ _).le.trans le_sup_left
  let v : V.1 := ⟨u, Submodule.mem_span_singleton_self u⟩
  let w : W.1 := ⟨𝔘.iso k l α u, Submodule.mem_span_singleton_self _⟩
  refine ⟨E, V, W, W', h, h', h'', p l V v, fun H => hu ?_⟩
  rw [hE k l α hα V W h v 0 w (add_zero _).symm,
    hE i k δ hδ W W' h' w 0 ⟨_, h' (Submodule.mem_map_of_mem w.2)⟩ (add_zero _).symm,
    hE i l _ _ V W' h'' v 0 ⟨_, h'' (Submodule.mem_map_of_mem v.2)⟩ (add_zero _).symm] at H
  exact congrArg Subtype.val (hp i W' H).symm

end CoherentSphere

/-- The mapping cone of the basepoint inclusion `* → E'` is `E'`, for every `G`-spectrum `E'`. -/
theorem GSpectrum.exists_mappingCone_fromPointGHom (E' : GSpectrum.{w, u, v} 𝒰) :
    ∃ C : GSpectrum.MappingCone (ChangeOfGroupSanity.fromPointGHom E'), C.spectrum = E' :=
  ⟨ChangeOfGroupSanity.fromPointMappingCone E', rfl⟩

/-- The mapping cylinder of the basepoint inclusion `* → E'` is `E'`, for every `G`-spectrum
`E'`. -/
theorem GSpectrum.exists_mappingCylinder_fromPointGHom (E' : GSpectrum.{w, u, v} 𝒰) :
    ∃ M : GSpectrum.MappingCylinder (ChangeOfGroupSanity.fromPointGHom E'), M.spectrum = E' :=
  ⟨ChangeOfGroupSanity.fromPointMappingCylinder E', rfl⟩

end CoordinateFree
