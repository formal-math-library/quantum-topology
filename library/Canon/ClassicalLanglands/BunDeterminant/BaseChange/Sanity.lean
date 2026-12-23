import Canon.ClassicalLanglands.BunDeterminant.BaseChange
import Canon.ClassicalLanglands.DetCohomology.Sanity
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PerfectAlong
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.BaseChangeIdentity
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Unit
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.CharacterBundle

/-!
# Tests for base change of determinants of cohomology

Vector bundles on the product of a smooth projective curve with a base are families in the sense of
the definition, and the structure sheaf of the affine line is none: its direct image is not perfect.
For the trivial family over the affine line, with fibre a point or the projective line, a section of
the determinant of cohomology is a polynomial, and base change to a point of the line evaluates it.
The base change map is the one that `AlgebraicGeometry.IsDetBaseChange` describes. It is an
isomorphism, it is natural in isomorphisms of modules, along the identity it is the identity, and
along a composite it is the composite.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.DetBaseChangeSanity

open _root_.AlgebraicGeometry.DetCohomology _root_.DetCohomology Polynomial DetCohomologySanity

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' S'' : Over (Spec (.of k))} {φ : S' ⟶ S} {E E' : (Total f S).Modules}

/-- **The case of the source**: every vector bundle on the product of a smooth projective curve with
a base has base change maps. -/
theorem isBundleFamily_curve [IsAlgClosed k] [IsSmoothProjectiveCurve f] (hE : E.IsVectorBundle) :
    IsBundleFamily E :=
  .inl ⟨hE, .inl ⟨inferInstance, inferInstance⟩⟩

/-- The structure sheaf of the affine line over a finite field is no family: its direct image is not
perfect, as the affine line has infinitely many functions. -/
theorem not_isBundleFamily_affineLine (k : Type u) [Field k] [Finite k] :
    ¬ IsBundleFamily (f := Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
      (S := Over.mk (𝟙 (Spec (.of k)))) (Scheme.Modules.structureModule _) := by
  intro h
  let f := Spec.map (CommRingCat.ofHom (algebraMap k k[X]))
  let S : Over (Spec (.of k)) := Over.mk (𝟙 _)
  let x : S.left := Classical.arbitrary (PrimeSpectrum k)
  obtain ⟨V, hx, ⟨a⟩⟩ := h.exists_resolution x
  have hV : V.1 = ⊤ := top_le_iff.1 fun y _ => (Subsingleton.elim (α := PrimeSpectrum k) x y) ▸ hx
  have hb : box f S ⊤ V.1 = ⊤ := by
    rw [hV]
    exact inf_idem _
  have : Finite Γ(S.left, V.1) := by
    rw [hV]
    exact Finite.of_equiv k (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.toEquiv
  have : Infinite Γ(DetCohomology.Total f S, box f S ⊤ V.1) := by
    rw [hb]
    have : Infinite Γ(Spec (.of k[X]), ⊤) := Infinite.of_injective _
      (Scheme.ΓSpecIso (.of k[X])).commRingCatIsoToRingEquiv.symm.injective
    have : IsIso (pullback.fst f S.hom) := inferInstanceAs (IsIso (pullback.fst f (𝟙 _)))
    exact Infinite.of_injective ((pullback.fst f S.hom).app ⊤)
      (ConcreteCategory.bijective_of_isIso _).1
  let U : (Spec (.of k[X])).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  refine this.not_finite (Finite.of_surjective
    (fun y : Fin a.rank₀ → Γ(S.left, V.1) => combination₀ a.gen₀ y U) fun s => ?_)
  obtain ⟨y, -, hy⟩ := (DetCohomologySanity.isQuasiIso_self a).surjective₀
    (fun W => resSec _ (box_mono le_top le_rfl) s) (by
      funext W W'
      exact sub_eq_zero.2 ((resSec_resSec _ _ _ _).trans (resSec_resSec _ _ _ _).symm))
  exact ⟨y, (congrFun hy U).trans (Scheme.Modules.res_self
    (M := Scheme.Modules.structureModule (DetCohomology.Total f S)) s)⟩

/-- The base change map is the only map that is compatible with the generators of resolutions. -/
theorem eq_detBaseChange_iff (hE : IsBundleFamily E)
    (β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)) :
    detBaseChange φ hE = β ↔ IsDetBaseChange φ E β :=
  ⟨fun h => h ▸ isDetBaseChange_detBaseChange hE, detBaseChange_eq hE⟩

/-- The base change map is an isomorphism. -/
theorem isIso_detBaseChange (hE : IsBundleFamily E) : IsIso (detBaseChange φ hE) :=
  inferInstance

/-- The base change map pulls back the coordinate at a resolution to the coordinate at the pulled
back resolution. -/
theorem value_detBaseChange (hE : IsBundleFamily E) {V : S.left.affineOpens} {V' : S'.left.affineOpens}
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) (ω : Γ(detCohomology f S E, V.1)) (a : Resolution E V)
    (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) V')
    (hb : b.toFrame = a.toFrame.pullback φ h) :
    value ((detBaseChange φ hE).app V'.1
        (Scheme.Modules.pullbackSectionHom φ.left (detCohomology f S E) h ω)) V' le_rfl b =
      φ.left.appLE V.1 V'.1 h (value ω V le_rfl a) :=
  (isDetBaseChange_detBaseChange hE).value_app h hb ω

/-- The structure sheaf over a point is a family of vector bundles. -/
theorem isBundleFamily_pointUnit (T : Over (Spec (.of k))) : IsBundleFamily (pointUnit T) :=
  .inl ⟨isVectorBundle_structureModule _, .inr inferInstance⟩

/-- **The value over a point.** -/
theorem value_detBaseChange_pointUnit {T T' : Over (Spec (.of k))} (φ : T' ⟶ T)
    {V : T.left.affineOpens} {V' : T'.left.affineOpens} (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1)
    (ω : Γ(detCohomology (𝟙 _) T (pointUnit T), V.1)) :
    value ((detBaseChange φ (isBundleFamily_pointUnit T) ≫
        detCohomologyMap (Scheme.Modules.pullbackUnitIso (totalMap (𝟙 _) φ))).app V'.1
          (Scheme.Modules.pullbackSectionHom φ.left _ h ω)) V' le_rfl (unitResolution V') =
      φ.left.appLE V.1 V'.1 h (value ω V le_rfl (unitResolution V)) := by
  refine value_detBaseChange (isBundleFamily_pointUnit T) h ω (unitResolution V)
    ((unitResolution V').map (Scheme.Modules.pullbackUnitIso (totalMap (𝟙 _) φ)).symm)
    (Frame.ext rfl rfl (heq_of_eq (funext fun j => j.elim0)) (heq_of_eq (funext₂ fun _ U => ?_))
      (heq_of_eq (funext fun j => j.elim0)))
  let ψ := totalMap (𝟙 (Spec (.of k))) φ
  let W := box (𝟙 (Spec (.of k))) T' U.1 V'.1
  have e := Scheme.Modules.pullbackUnitIso_app_pullbackSection ψ
    (box_le_preimage_totalMap φ U.1 h) (1 : Γ(Total (𝟙 (Spec (.of k))) T, box (𝟙 _) T U.1 V.1))
  rw [map_one] at e
  exact (congrArg ((Scheme.Modules.pullbackUnitIso ψ).inv.app W) e).symm.trans
    (ConcreteCategory.congr_hom (congrArg (fun η => η.app W)
      (Scheme.Modules.pullbackUnitIso ψ).hom_inv_id) _)

variable (k) in
/-- The affine line as a base. -/
abbrev line : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (C : k →+* k[X])))

/-- The point of the line with coordinate `c`. -/
abbrev linePoint (c : k) : Over.mk (𝟙 (Spec (.of k))) ⟶ line k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (evalRingHom c))) ((Spec.map_comp _ _).symm.trans
    ((congrArg Spec.map (by ext; simp)).trans (Spec.map_id _)))

variable (k) in
/-- The whole line, as an affine open. -/
abbrev lineTop : (line k).left.affineOpens :=
  ⟨⊤, isAffineOpen_top (Spec (.of k[X]))⟩

/-- **The value for the trivial family over the affine line**: the section of the determinant of
cohomology with coordinate the polynomial `p` has coordinate `p(c)` at the point `c`. -/
theorem value_detBaseChange_line (c : k) (p : k[X])
    (ω : Γ(detCohomology (𝟙 _) (line k) (pointUnit (line k)), ⊤))
    (hω : value ω (lineTop k) le_rfl (unitResolution _) = (Scheme.ΓSpecIso (.of k[X])).inv p) :
    value ((detBaseChange (linePoint c) (isBundleFamily_pointUnit (line k)) ≫
        detCohomologyMap (Scheme.Modules.pullbackUnitIso (totalMap (𝟙 _) (linePoint c)))).app ⊤
          (Scheme.Modules.pullbackSectionHom (linePoint c).left _ le_rfl ω)) (pointTop k) le_rfl
        (unitResolution _) = (Scheme.ΓSpecIso (.of k)).inv (p.eval c) := by
  refine (value_detBaseChange_pointUnit (linePoint c) (V := lineTop k) (V' := pointTop k) le_rfl
    ω).trans ?_
  rw [hω]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (evalRingHom c))) p).symm

/-- **The value for the trivial family on the projective line over the affine line**: the structure
sheaf is resolved with ranks `1` and `0`, and the section of the determinant of cohomology with
coordinate the polynomial `p` at this resolution has coordinate `p(c)` at its restriction to the
point `c`. -/
theorem exists_value_projectiveLine (k : Type u) [Field k] [IsAlgClosed k] :
    ∃ (E : (Total (projectiveLine k).hom (line k)).Modules) (hE : IsBundleFamily E)
      (a : Resolution E (lineTop k)), Nonempty (E ≅ Scheme.Modules.structureModule _) ∧
        a.rank₀ = 1 ∧ a.rank₁ = 0 ∧
        ∀ (c : k) (p : k[X]) (ω : Γ(detCohomology (projectiveLine k).hom (line k) E, ⊤)),
          value ω (lineTop k) le_rfl a = (Scheme.ΓSpecIso (.of k[X])).inv p →
          value ((detBaseChange (linePoint c) hE).app ⊤
              (Scheme.Modules.pullbackSectionHom (linePoint c).left _ le_rfl ω)) (pointTop k)
              le_rfl (a.pullback (linePoint c) (hE.isQuasiIso_pullback _ _ a) (pointTop k) le_rfl) =
            (Scheme.ΓSpecIso (.of k)).inv (p.eval c) := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  obtain ⟨a, h₀, h₁⟩ := exists_resolution_projectiveLine k
  let ψ : line k ⟶ specBase k := Over.homMk (line k).hom (Category.comp_id _)
  have hE : IsBundleFamily (totalUnit (projectiveLine k).hom) :=
    isBundleFamily_curve (isVectorBundle_structureModule _)
  refine ⟨_, hE.pullback ψ, a.pullback ψ (hE.isQuasiIso_pullback _ _ a) (lineTop k) le_top,
    ⟨Scheme.Modules.pullbackUnitIso _⟩, h₀, h₁, fun c p ω hω => ?_⟩
  refine (value_detBaseChange (hE.pullback ψ) (V := lineTop k) (V' := pointTop k) le_rfl ω _ _
    rfl).trans ?_
  rw [hω]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (evalRingHom c))) p).symm

/-- Along the identity of the base the base change map is the identity of `D(E)`. -/
theorem detBaseChange_id (hE : IsBundleFamily E) :
    detBaseChange (𝟙 S) hE = (Scheme.Modules.pullbackId S.left).hom.app (detCohomology f S E) ≫
      detCohomologyMap (totalIdIso f (𝟙 S) rfl E).symm :=
  detBaseChange_eq hE (isDetBaseChange_id E)

/-- Along a composite the base change map is the composite of the base change maps. -/
theorem detBaseChange_comp (φ : S'' ⟶ S') (ψ : S' ⟶ S) (hE : IsBundleFamily E) :
    (Scheme.Modules.pullbackComp φ.left ψ.left).hom.app (detCohomology f S E) ≫
        detBaseChange (φ ≫ ψ) hE =
      (Scheme.Modules.pullback φ.left).map (detBaseChange ψ hE) ≫
        detBaseChange φ (hE.pullback ψ) ≫ detCohomologyMap (pullbackTotalIso E φ ψ) :=
  isDetBaseChange_comp φ ψ hE.exists_resolution (hE.isQuasiIso_pullback ψ)
    (hE.isQuasiIso_pullback (φ ≫ ψ)) (isDetBaseChange_detBaseChange hE)
    (isDetBaseChange_detBaseChange (hE.pullback ψ)) (isDetBaseChange_detBaseChange hE)

/-- The base change map is natural in isomorphisms of modules. -/
theorem detBaseChange_natural (hE : IsBundleFamily E) (hE' : IsBundleFamily E') (e : E ≅ E') :
    (Scheme.Modules.pullback φ.left).map (detCohomologyMap e) ≫ detBaseChange φ hE' =
      detBaseChange φ hE ≫
        detCohomologyMap ((Scheme.Modules.pullback (totalMap f φ)).mapIso e) :=
  isDetBaseChange_natural φ e hE.exists_resolution (hE.isQuasiIso_pullback φ)
    hE'.exists_resolution (hE'.isQuasiIso_pullback φ) (isDetBaseChange_detBaseChange hE)
    (isDetBaseChange_detBaseChange hE')

/-- The action of the identity on determinants of cohomology is the identity. -/
theorem detCohomologyHom_id : detCohomologyHom (𝟙 E) = 𝟙 (detCohomology f S E) := by
  rw [detCohomologyHom_of_isIso, show asIso (𝟙 E) = Iso.refl E from Iso.ext rfl]
  exact DetCohomologySanity.detCohomologyMap_refl

end AlgebraicGeometry.DetBaseChangeSanity

end
