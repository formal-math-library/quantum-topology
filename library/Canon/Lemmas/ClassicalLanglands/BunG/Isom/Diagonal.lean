/-
The diagonal of the stack of bundles on a curve is affine.
-/
import Canon.Lemmas.AlgebraicGeometry.StackCriterion.Diagonal
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Stack
import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Family

/-!
# The affine diagonal of the stack of bundles on a curve

For two torsors on `X × Spec R`, realised by families on two charts, the universal pair of maps of
families gives a universal pair of maps of torsors over an affine scheme over `Spec R`.  As the
bundles form a stack, the diagonal is therefore affine.

## Main results

* `ClassicalLanglands.Bun.exists_universalPair_spec`: the universal pair over an affine base.
* `ClassicalLanglands.Bun.hasSchematicDiagonal_isAffineHom`: the diagonal is affine.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.Picard (TwoChartCover)

namespace ClassicalLanglands

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

namespace BunG.IsRealisation

variable {C : TwoChartCover X.hom} {R W S : Type u} [CommRing R] [Algebra k R] [CommRing W]
  [Algebra k W] [CommRing S] [Algebra k S]
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {T : TwoChartTorsor H C.toTwoChartCurve R} {q₀ : T.P₀.torsor.tot ⟶ E.tot}
  {q₁ : T.P₁.torsor.tot ⟶ E.tot}
  {E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of W)).asOver (Spec (.of k)))}
  {T' : TwoChartTorsor H C.toTwoChartCurve W} {q₀' : T'.P₀.torsor.tot ⟶ E'.tot}
  {q₁' : T'.P₁.torsor.tot ⟶ E'.tot}
  {E'' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of S)).asOver (Spec (.of k)))}
  {T'' : TwoChartTorsor H C.toTwoChartCurve S} {q₀'' : T''.P₀.torsor.tot ⟶ E''.tot}
  {q₁'' : T''.P₁.torsor.tot ⟶ E''.tot}
  {ι : R →ₐ[k] W} {g : W →ₐ[k] S} {f : R →ₐ[k] S}
  {y : E'.tot ⟶ E.tot} {x : E''.tot ⟶ E'.tot} {z : E''.tot ⟶ E.tot}
  {u : TwoChartTorsor.Hom ι T T'} {w : TwoChartTorsor.Hom g T' T''}
  {v : TwoChartTorsor.Hom f T T''}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The base change of a composite is the composite of the base changes. -/
theorem whiskerLeft_comp_spec (hf : g.comp ι = f) :
    X ◁ algHomEquivSpec g ≫ X ◁ algHomEquivSpec ι = X ◁ algHomEquivSpec f := by
  rw [← MonoidalCategory.whiskerLeft_comp, ← algHomEquivSpec_comp, hf]

/-- The map of torsors of a composite of maps of families. -/
theorem specMap_comp_comp (h₀ : w.map₀.comp u.map₀ = v.map₀) (h₁ : w.map₁.comp u.map₁ = v.map₁) :
    w.hom₀.specMap ≫ u.hom₀.specMap = v.hom₀.specMap ∧
      w.hom₁.specMap ≫ u.hom₁.specMap = v.hom₁.specMap :=
  ⟨(algHomEquivSpec_comp _ _).symm.trans (congrArg _ h₀),
    (algHomEquivSpec_comp _ _).symm.trans (congrArg _ h₁)⟩

/-- A composite of maps of families gives the composite of the maps of torsors. -/
theorem comp_eq (h : IsRealisation E T q₀ q₁) (h'' : IsRealisation E'' T'' q₀'' q₁'')
    (hf : g.comp ι = f) (hy : IsBaseChange E' E (X ◁ algHomEquivSpec ι) y)
    (hx : IsBaseChange E'' E' (X ◁ algHomEquivSpec g) x)
    (hz : IsBaseChange E'' E (X ◁ algHomEquivSpec f) z)
    (hu : q₀' ≫ y = u.hom₀.specMap ≫ q₀ ∧ q₁' ≫ y = u.hom₁.specMap ≫ q₁)
    (hw : q₀'' ≫ x = w.hom₀.specMap ≫ q₀' ∧ q₁'' ≫ x = w.hom₁.specMap ≫ q₁')
    (hv : q₀'' ≫ z = v.hom₀.specMap ≫ q₀ ∧ q₁'' ≫ z = v.hom₁.specMap ≫ q₁)
    (h₀ : w.map₀.comp u.map₀ = v.map₀) (h₁ : w.map₁.comp u.map₁ = v.map₁) : x ≫ y = z := by
  obtain ⟨e₀, e₁⟩ := specMap_comp_comp h₀ h₁
  refine (h.existsUnique_map h'' v).unique ⟨whiskerLeft_comp_spec hf ▸ hx.comp hy, ?_, ?_⟩
    ⟨hz, hv.1, hv.2⟩
  · rw [reassoc_of% hw.1, hu.1, reassoc_of% e₀]
  · rw [reassoc_of% hw.2, hu.2, reassoc_of% e₁]

/-- A composite of maps of torsors comes from the composite of the maps of families. -/
theorem maps_comp_eq (h : IsRealisation E T q₀ q₁) (h'' : IsRealisation E'' T'' q₀'' q₁'')
    (hf : g.comp ι = f) (hy : IsBaseChange E' E (X ◁ algHomEquivSpec ι) y)
    (hx : IsBaseChange E'' E' (X ◁ algHomEquivSpec g) x)
    (hu : q₀' ≫ y = u.hom₀.specMap ≫ q₀ ∧ q₁' ≫ y = u.hom₁.specMap ≫ q₁)
    (hw : q₀'' ≫ x = w.hom₀.specMap ≫ q₀' ∧ q₁'' ≫ x = w.hom₁.specMap ≫ q₁')
    (hv : q₀'' ≫ x ≫ y = v.hom₀.specMap ≫ q₀ ∧ q₁'' ≫ x ≫ y = v.hom₁.specMap ≫ q₁) :
    w.map₀.comp u.map₀ = v.map₀ ∧ w.map₁.comp u.map₁ = v.map₁ ∧ w.map.comp u.map = v.map := by
  subst hf
  have hxy : IsBaseChange E'' E (X ◁ algHomEquivSpec (g.comp ι)) (x ≫ y) :=
    whiskerLeft_comp_spec (ι := ι) (g := g) (f := g.comp ι) (X := X) rfl ▸ hx.comp hy
  have e : w.comp u = v := by
    refine (h.existsUnique_hom h'' hxy).unique ⟨?_, ?_⟩ ⟨hv.1.symm, hv.2.symm⟩
    · rw [show (w.comp u).hom₀.specMap = w.hom₀.specMap ≫ u.hom₀.specMap from
        algHomEquivSpec_comp _ _, Category.assoc, ← hu.1, ← reassoc_of% hw.1]
    · rw [show (w.comp u).hom₁.specMap = w.hom₁.specMap ≫ u.hom₁.specMap from
        algHomEquivSpec_comp _ _, Category.assoc, ← hu.2, ← reassoc_of% hw.2]
  subst e
  exact ⟨rfl, rfl, rfl⟩

end BunG.IsRealisation

namespace Bun

open BunG (IsRealisation TwoChartTorsor exists_isRealisation_family exists_isRealisation_torsor)

/-- An affine test scheme is the spectrum of an algebra. -/
theorem exists_specIso {k : Type u} [CommRing k] (S : Over (Spec (CommRingCat.of k)))
    [IsAffine S.left] : ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R),
      Nonempty ((Spec (.of R)).asOver (Spec (.of k)) ≅ S) := by
  let φ := Spec.preimage (S.left.isoSpec.inv ≫ S.hom)
  let _ : Algebra k Γ(S.left, ⊤) := φ.hom.toAlgebra
  exact ⟨Γ(S.left, ⊤), inferInstance, inferInstance,
    ⟨Over.isoMk S.left.isoSpec.symm (Spec.map_preimage _).symm⟩⟩

variable {R : Type u} [CommRing R] [Algebra k R]

/-- Two families over an affine base have a pair of maps to them from a family over an affine base,
of finite type over it, that is universal among pairs from families over spectra. -/
theorem exists_universalPair_spec (C : TwoChartCover X.hom)
    (E E₂ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))) :
    ∃ (c : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) (φ : c ⟶ ⟨_, E⟩) (ψ : c ⟶ ⟨_, E₂⟩),
      φ.base = ψ.base ∧ IsAffine c.base.left ∧ LocallyOfFiniteType φ.base.left ∧
      ∀ (S : Type u) [CommRing S] [Algebra k S]
        (E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
          (X ⊗ (Spec (.of S)).asOver (Spec (.of k))))
        (φ' : (⟨_, E'⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ ⟨_, E⟩)
        (ψ' : (⟨_, E'⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ ⟨_, E₂⟩),
        φ'.base = ψ'.base → ∃! χ : ⟨_, E'⟩ ⟶ c, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ' := by
  obtain ⟨T, a₀, a₁, hT⟩ := exists_isRealisation_family C E
  obtain ⟨T₂, b₀, b₁, hT₂⟩ := exists_isRealisation_family C E₂
  obtain ⟨W, _, _, ι, U, u, v, hι, huniv⟩ := T.exists_isom T₂
  obtain ⟨EW, r₀, r₁, hU⟩ := exists_isRealisation_torsor U
  obtain ⟨y, ⟨hy, hy'⟩, -⟩ := hT.existsUnique_map hU u
  obtain ⟨y₂, ⟨hy₂, hy₂'⟩, -⟩ := hT₂.existsUnique_map hU v
  refine ⟨⟨_, EW⟩, ⟨algHomEquivSpec ι, ⟨y, hy.isPullback, hy.act⟩⟩,
    ⟨algHomEquivSpec ι, ⟨y₂, hy₂.isPullback, hy₂.act⟩⟩, rfl,
    inferInstanceAs (IsAffine (Spec _)),
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 hι, fun S _ _ E' φ' ψ' hb ↦ ?_⟩
  obtain ⟨T', c₀, c₁, hT'⟩ := exists_isRealisation_family C E'
  obtain ⟨f, hf⟩ : ∃ f, algHomEquivSpec f = φ'.base :=
    ⟨algHomEquivSpec.symm φ'.base, algHomEquivSpec.apply_symm_apply _⟩
  have hz : IsBaseChange E' E (X ◁ algHomEquivSpec f) φ'.map.hom :=
    ⟨hf.symm ▸ φ'.map.isPullback, φ'.map.act_hom⟩
  have hz₂ : IsBaseChange E' E₂ (X ◁ algHomEquivSpec f) ψ'.map.hom :=
    ⟨(hb ▸ hf).symm ▸ ψ'.map.isPullback, ψ'.map.act_hom⟩
  obtain ⟨u', hu', -⟩ := hT.existsUnique_hom hT' hz
  obtain ⟨v', hv', -⟩ := hT₂.existsUnique_hom hT' hz₂
  obtain ⟨g, ⟨hgι, w, hwu, hwv⟩, hguniq⟩ := huniv S f T' u' v'
  obtain ⟨x, ⟨hx, hx'⟩, -⟩ := hU.existsUnique_map hT' w
  have hbase : algHomEquivSpec g ≫ algHomEquivSpec ι = φ'.base := by
    rw [← algHomEquivSpec_comp, hgι, hf]
  refine ⟨⟨algHomEquivSpec g, ⟨x, hx.isPullback, hx.act⟩⟩, ⟨Hom.ext' hbase ?_,
    Hom.ext' (hbase.trans hb) ?_⟩, fun χ ⟨hχ, hχ₂⟩ ↦ ?_⟩
  · exact IsRealisation.comp_eq hT hT' hgι hy hx hz hy' hx' ⟨hu'.1.symm, hu'.2.symm⟩ hwu.1 hwu.2.1
  · exact IsRealisation.comp_eq hT₂ hT' hgι hy₂ hx hz₂ hy₂' hx' ⟨hv'.1.symm, hv'.2.symm⟩
      hwv.1 hwv.2.1
  obtain ⟨g', hg'⟩ : ∃ g', algHomEquivSpec g' = χ.base :=
    ⟨algHomEquivSpec.symm χ.base, algHomEquivSpec.apply_symm_apply _⟩
  have hx₂ : IsBaseChange E' EW (X ◁ algHomEquivSpec g') χ.map.hom :=
    ⟨hg'.symm ▸ χ.map.isPullback, χ.map.act_hom⟩
  have hg'ι : g'.comp ι = f := algHomEquivSpec.injective <| by
    rw [algHomEquivSpec_comp, hg', hf]
    exact congrArg (·.base) hχ
  obtain ⟨w', hw', -⟩ := hU.existsUnique_hom hT' hx₂
  have hw'' : c₀ ≫ χ.map.hom = w'.hom₀.specMap ≫ r₀ ∧ c₁ ≫ χ.map.hom = w'.hom₁.specMap ≫ r₁ :=
    ⟨hw'.1.symm, hw'.2.symm⟩
  have hzy : χ.map.hom ≫ y = φ'.map.hom := congrArg (·.map.hom) hχ
  have hzy₂ : χ.map.hom ≫ y₂ = ψ'.map.hom := congrArg (·.map.hom) hχ₂
  have e := IsRealisation.maps_comp_eq hT hT' hg'ι hy hx₂ hy' hw'' (v := u')
    ⟨(congrArg (c₀ ≫ ·) hzy).trans hu'.1.symm, (congrArg (c₁ ≫ ·) hzy).trans hu'.2.symm⟩
  have e₂ := IsRealisation.maps_comp_eq hT₂ hT' hg'ι hy₂ hx₂ hy₂' hw'' (v := v')
    ⟨(congrArg (c₀ ≫ ·) hzy₂).trans hv'.1.symm, (congrArg (c₁ ≫ ·) hzy₂).trans hv'.2.symm⟩
  obtain rfl : g' = g := hguniq g' ⟨hg'ι, w', e, e₂⟩
  obtain rfl : w' = w :=
    (u.existsUnique_factor (fun r ↦ (DFunLike.congr_fun hgι r).symm) u').unique e hwu
  refine Hom.ext' hg'.symm ?_
  exact (hU.existsUnique_map hT' w').unique ⟨hx₂, hw''⟩ ⟨hx, hx'⟩

/-- Two families over one affine base have a pair of maps to them from a family over an affine
base, of finite type over it, that is universal among pairs from families over affine bases. -/
theorem exists_universalPair (a b : Bun X ((Spec (.of H)).asOver (Spec (.of k))))
    (h : toBase.obj a = toBase.obj b) (ha : IsAffine (toBase.obj a).left)
    (C : TwoChartCover X.hom) :
    ∃ (c : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) (φ : c ⟶ a) (ψ : c ⟶ b),
      toBase.map φ ≫ eqToHom h = toBase.map ψ ∧ IsAffineHom (toBase.map φ).left ∧
      LocallyOfFiniteType (toBase.map φ).left ∧
      ∀ (c' : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) (φ' : c' ⟶ a) (ψ' : c' ⟶ b),
        IsAffine (toBase.obj c').left → toBase.map φ' ≫ eqToHom h = toBase.map ψ' →
          ∃! χ : c' ⟶ c, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ' := by
  let G := (Spec (.of H)).asOver (Spec (.of k))
  obtain ⟨S, A⟩ := a
  obtain ⟨S', A'⟩ := b
  change S = S' at h
  subst h
  have : IsAffine S.left := ha
  obtain ⟨R, _, _, ⟨e⟩⟩ := exists_specIso S
  let aR : Bun X G := ⟨_, A.pullback (X ◁ e.hom)⟩
  let bR : Bun X G := ⟨_, A'.pullback (X ◁ e.hom)⟩
  let α : aR ⟶ ⟨S, A⟩ := ⟨e.hom, .ofPullback _ _⟩
  let β : bR ⟶ ⟨S, A'⟩ := ⟨e.hom, .ofPullback _ _⟩
  have hiso : ∀ {x y : Bun X G} (m : x ⟶ y), IsIso m.base → IsIso m := fun m hm ↦
    have : IsIso (toBase.map m) := hm
    Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := toBase) m
  have : IsIso α := hiso α (inferInstanceAs (IsIso e.hom))
  have : IsIso β := hiso β (inferInstanceAs (IsIso e.hom))
  obtain ⟨c, φ, ψ, hc, hcaff, hcft, huniv⟩ := exists_universalPair_spec C
    (A.pullback (X ◁ e.hom)) (A'.pullback (X ◁ e.hom))
  refine ⟨c, φ ≫ α, ψ ≫ β, ?_, ?_, ?_, fun c' φ' ψ' hc' e' ↦ ?_⟩
  · exact (Category.comp_id _).trans (congrArg (· ≫ e.hom) hc)
  · have : IsAffine c.base.left := hcaff
    exact isAffineHom_of_isAffine (φ ≫ α).base.left
  · have : LocallyOfFiniteType φ.base.left := hcft
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    exact inferInstanceAs (LocallyOfFiniteType (φ.base.left ≫ e.hom.left))
  have hb' : φ'.base = ψ'.base := (Category.comp_id _).symm.trans e'
  obtain ⟨S₁, A₁⟩ := c'
  have : IsAffine S₁.left := hc'
  obtain ⟨R₁, _, _, ⟨e₁⟩⟩ := exists_specIso S₁
  let c₁ : Bun X G := ⟨_, A₁.pullback (X ◁ e₁.hom)⟩
  let γ : c₁ ⟶ ⟨S₁, A₁⟩ := ⟨e₁.hom, .ofPullback _ _⟩
  have : IsIso γ := hiso γ (inferInstanceAs (IsIso e₁.hom))
  have hinv : (inv α).base = e.inv ∧ (inv β).base = e.inv :=
    ⟨(Iso.inv_ext (f := e) (congrArg (·.base) (IsIso.hom_inv_id α))).symm,
      (Iso.inv_ext (f := e) (congrArg (·.base) (IsIso.hom_inv_id β))).symm⟩
  obtain ⟨χ, ⟨h₁, h₂⟩, huniq⟩ := huniv R₁ _ (γ ≫ φ' ≫ inv α) (γ ≫ ψ' ≫ inv β) (by
    simp [comp_base, hinv.1, hinv.2, hb'])
  refine ⟨inv γ ≫ χ, ⟨?_, ?_⟩, fun χ' ⟨h₁', h₂'⟩ ↦ ?_⟩
  · simp [reassoc_of% h₁]
  · simp [reassoc_of% h₂]
  · refine ((IsIso.eq_inv_comp γ).2 (huniq (γ ≫ χ') ⟨?_, ?_⟩))
    · rw [Category.assoc, ← h₁']
      simp
    · rw [Category.assoc, ← h₂']
      simp

set_option backward.isDefEq.respectTransparency false in
/-- **The diagonal of the stack of bundles on a curve is affine.** -/
theorem hasSchematicDiagonal_isAffineHom :
    (toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).HasSchematicDiagonal
      @IsAffineHom := by
  have : IsAffine ((Spec (.of H)).asOver (Spec (.of k))).left := inferInstanceAs (IsAffine (Spec _))
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    isAffineHom_of_isAffine _
  have := isStackInGroupoids (C := X) (G := (Spec (.of H)).asOver (Spec (.of k)))
  have := CurveBridge.isIntegral X.hom
  obtain ⟨x, hx⟩ := CurveBridge.exists_isClosed_singleton X.hom
  obtain ⟨C, -⟩ := Picard.exists_twoChartCover_notMem X.hom ⟨x, hx⟩
  exact Functor.StackCriterion.hasSchematicDiagonal_of_affine _
    fun a b h ha ↦
      let ⟨c, φ, ψ, h₁, h₂, _, h₃⟩ := exists_universalPair a b h ha C
      ⟨c, φ, ψ, h₁, h₂, h₃⟩

end Bun

end ClassicalLanglands
