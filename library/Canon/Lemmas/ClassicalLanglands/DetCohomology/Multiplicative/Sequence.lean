import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.TwoCover
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.ShortExact

/-!
# Čech complexes of a short exact sequence

A map of modules on `X × S` acts on the Čech complexes over an open of `S`. For a short exact
sequence of quasi-coherent modules, over an affine open of `S`, and a curve covered by two affine
opens, the complexes form a termwise short exact sequence: cocycles of degree `1` lift because
they are cohomologous to cocycles on the overlap of the two opens.

## Main statements

* `AlgebraicGeometry.DetCohomology.cechMap`.
* `AlgebraicGeometry.DetCohomology.isShortExact_cechMap`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E E' E'' : (Total f S).Modules} {V : S.left.Opens}

/-- The image of sections on a box under a map of modules. -/
def mapBox (φ : E ⟶ E') (U : X.Opens) (V : S.left.Opens) :
    Γ(E, box f S U V) →ₗ[Γ(S.left, V)] Γ(E', box f S U V) where
  toFun := φ.app (box f S U V)
  map_add' := map_add _
  map_smul' r m := app_act φ r m

/-- A map of modules commutes with restriction between boxes. -/
theorem mapBox_resBox (φ : E ⟶ E') {U U' : X.Opens} (h : U' ≤ U) (m : Γ(E, box f S U V)) :
    mapBox φ U' V (resBox h m) = resBox h (mapBox φ U V m) :=
  app_resSec φ _ m

/-- The image of degree `0` cochains under a map of modules, as a linear map. -/
def mapCech₀ (φ : E ⟶ E') : Cochain₀ E V →ₗ[Γ(S.left, V)] Cochain₀ E' V where
  toFun := mapCochain₀ φ
  map_add' c c' := funext fun U => map_add (mapBox φ U.1 V) (c U) (c' U)
  map_smul' r c := funext fun U => map_smul (mapBox φ U.1 V) r (c U)

/-- The image of cocycles under a map of modules, as a linear map. -/
def mapCech₁ (φ : E ⟶ E') : cocycles E V →ₗ[Γ(S.left, V)] cocycles E' V where
  toFun s := ⟨mapCochain₁ φ s.1, s.2.map φ⟩
  map_add' s t := Subtype.ext <| funext₂ fun U U' =>
    map_add (mapBox φ (U.1 ⊓ U'.1) V) (s.1 U U') (t.1 U U')
  map_smul' r s := Subtype.ext <| funext₂ fun U U' =>
    map_smul (mapBox φ (U.1 ⊓ U'.1) V) r (s.1 U U')

variable (V) in
/-- The map of Čech complexes of a map of modules. -/
def cechMap (φ : E ⟶ E') : Square (cechDiff E V) (cechDiff E' V) :=
  ⟨mapCech₀ φ, mapCech₁ φ, fun c => Subtype.ext (mapCochain₁_differential φ c).symm⟩

/-- Maps of modules act on Čech complexes functorially. -/
theorem cechMap_comp (φ : E ⟶ E') (ψ : E' ⟶ E'') :
    cechMap V (φ ≫ ψ) = (cechMap V φ).comp (cechMap V ψ) :=
  rfl

variable {T : ShortComplex (Total f S).Modules}

/-- Sections on an affine box in a short exact sequence of quasi-coherent modules. -/
theorem mapBox_shortExact (hT : T.ShortExact) [T.X₁.IsQuasicoherent] [T.X₂.IsQuasicoherent]
    [T.X₃.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    Function.Injective (mapBox T.f U V) ∧ Function.Exact (mapBox T.f U V) (mapBox T.g U V) ∧
      Function.Surjective (mapBox T.g U V) := by
  have := hT.mono_f
  have := hT.epi_g
  refine ⟨Scheme.Modules.app_injective_of_mono T.f _, fun x => ⟨fun hx => ?_, ?_⟩,
    Scheme.Modules.app_surjective_of_epi (isAffineOpen_box hU hV) T.g⟩
  · exact Scheme.Modules.exists_app_eq_of_exact hT.exact _ x hx
  · rintro ⟨y, rfl⟩
    exact congr(($(T.zero)).app (box f S U V) y)

/-- Over an affine open of the base the Čech complexes of a short exact sequence of quasi-coherent
modules form a short exact sequence of complexes. -/
theorem isShortExact_cechMap [IsSeparated f] (hT : T.ShortExact) [T.X₁.IsQuasicoherent]
    [T.X₂.IsQuasicoherent] [T.X₃.IsQuasicoherent] (hV : IsAffineOpen V) {U₀ U₁ : X.affineOpens}
    (hcov : U₀.1 ⊔ U₁.1 = ⊤) : IsShortExact (cechMap V T.f) (cechMap V T.g) := by
  have : IsSeparated (terminal.from X) := by
    rw [Subsingleton.elim (terminal.from X) (f ≫ terminal.from _)]
    infer_instance
  have hU : ∀ U U' : X.affineOpens, IsAffineOpen (U.1 ⊓ U'.1) := fun U U' => U.2.inf U'.2
  have h₀ := fun U : X.affineOpens => mapBox_shortExact hT U.2 hV
  have h₁ := fun U U' : X.affineOpens => mapBox_shortExact hT (hU U U') hV
  have hsurj₀ : Function.Surjective (cechMap V T.g).φ₀ := fun c => by
    choose c' hc' using fun U => (h₀ U).2.2 (c U)
    exact ⟨c', funext hc'⟩
  refine ⟨fun c c' h => funext fun U => (h₀ U).1 (congrFun h U),
    fun s t h => Subtype.ext <| funext₂ fun U U' => (h₁ U U').1
      (congrFun (congrFun (congrArg Subtype.val h) U) U'),
    hsurj₀, fun s => ?_, fun c => ⟨fun hc => ?_, ?_⟩, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := (h₁ U₀ U₁).2.2 (s.1 U₀ U₁)
    obtain ⟨t, p, ht⟩ := (isQuis_toPair hV U₀ U₁ hcov).surj₁ y
    obtain ⟨c, hc⟩ := (isQuis_toPair hV U₀ U₁ hcov).inj₁ (s - (cechMap V T.g).φ₁ t)
      (mapBox T.g U₀.1 V p.1, mapBox T.g U₁.1 V p.2) (by
        show s.1 U₀ U₁ - mapBox T.g (U₀.1 ⊓ U₁.1) V (t.1 U₀ U₁) =
          resBox inf_le_right (mapBox T.g U₁.1 V p.2) - resBox inf_le_left (mapBox T.g U₀.1 V p.1)
        rw [← mapBox_resBox, ← mapBox_resBox, ← map_sub, ← hy, sub_eq_iff_eq_add', ← map_add]
        exact congrArg _ ht)
    obtain ⟨c', rfl⟩ := hsurj₀ c
    refine ⟨t + cechDiff T.X₂ V c', ?_⟩
    rw [map_add, ← (cechMap V T.g).comm, hc, add_sub_cancel]
  · choose y hy using fun U => ((h₀ U).2.1 (c U)).1 (congrFun hc U)
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩
    exact funext fun U => (h₀ U).2.1.apply_apply_eq_zero (y U)
  · choose y hy using fun U U' =>
      ((h₁ U U').2.1 (s.1 U U')).1 (congrFun (congrFun (congrArg Subtype.val hs) U) U')
    have hyc : IsCocycle y := fun U U' U'' => by
      have := hT.mono_f
      refine Scheme.Modules.app_injective_of_mono T.f _ ?_
      simp only [map_add, app_resSec]
      erw [hy, hy, hy]
      exact s.2 U U' U''
    exact ⟨⟨y, hyc⟩, Subtype.ext (funext₂ hy)⟩
  · rintro ⟨y, rfl⟩
    exact Subtype.ext <| funext₂ fun U U' => (h₁ U U').2.1.apply_apply_eq_zero (y.1 U U')

end AlgebraicGeometry.DetCohomology
