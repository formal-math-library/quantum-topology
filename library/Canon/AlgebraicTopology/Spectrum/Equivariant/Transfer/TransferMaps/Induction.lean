import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller

/-!
# Induction of orthogonal spectra

For a subgroup `H` of a locally compact group `G`, the functor `Y ↦ G ⋉_H Y` from orthogonal
`H`-spectra to orthogonal `G`-spectra, left adjoint to restriction.

## Main definitions

* `ComplementaryLemmas.induction`: the induction functor.
* `ComplementaryLemmas.inductionAdjunction`: it is left adjoint to restriction.
-/

open CategoryTheory

universe u

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G}

/-- Morphisms of orthogonal spectra agree when they agree on each level. -/
theorem spectrumHom_ext {X Y : OrthogonalSpectrum.{u}} {f f' : X ⟶ Y}
    (h : ∀ n x, f.f n x = f'.f n x) : f = f' := by
  obtain ⟨f, _, _, _, _⟩ := f
  obtain ⟨f', _, _, _, _⟩ := f'
  obtain rfl : f = f' := funext fun n => funext fun x => h n x
  rfl

/-- Morphisms of orthogonal `G`-spectra agree when they agree on each level. -/
theorem gSpectrumHom_ext {X Y : OrthogonalGSpectrum.{u} G} {f f' : X ⟶ Y}
    (h : ∀ n x, f.hom.hom.f n x = f'.hom.hom.f n x) : f = f' :=
  ObjectProperty.hom_ext _ (Action.Hom.ext (spectrumHom_ext h))

/-- A morphism of orthogonal `G`-spectra commutes with the actions of `G` on the levels. -/
theorem gSpectrumHom_smul {X Y : OrthogonalGSpectrum.{u} G} (f : X ⟶ Y) (n : ℕ) (g : G)
    (x : X.obj.V.X n) : f.hom.hom.f n (g • x) = g • f.hom.hom.f n x :=
  congrArg (fun F : X.obj.V ⟶ Y.obj.V => F.f n x) (f.hom.comm g)

variable (Y : OrthogonalGSpectrum.{u} H)

/-- Level `n` of `G ⋉_H Y`: the balanced product `G ⋉_H Y_n`. -/
abbrev InductionLevel (n : ℕ) : Type u := H.BalancedProduct (Y.obj.V.X n) (Y.obj.V.base n)

variable {Y}

/-- The point `[g, y]` of `G ⋉_H Y_n`. -/
def inductionMk {n : ℕ} (g : G) (y : Y.obj.V.X n) : InductionLevel Y n := Quot.mk _ (g, y)

theorem inductionMk_base (n : ℕ) (g g' : G) :
    inductionMk (Y := Y) g (Y.obj.V.base n) = inductionMk g' (Y.obj.V.base n) :=
  Quot.sound (Or.inl ⟨rfl, rfl⟩)

theorem inductionMk_mul {n : ℕ} (g : G) (h : H) (y : Y.obj.V.X n) :
    inductionMk (Y := Y) (g * h) y = inductionMk g (h • y) :=
  Quot.sound (Or.inr ⟨g, h, y, rfl, rfl⟩)

theorem isQuotientMap_inductionMk (n : ℕ) :
    Topology.IsQuotientMap fun p : G × Y.obj.V.X n => inductionMk (Y := Y) p.1 p.2 :=
  isQuotientMap_quot_mk

theorem inductionLevel_ind {n : ℕ} {P : InductionLevel Y n → Prop}
    (h : ∀ g y, P (inductionMk g y)) (x) : P x :=
  Quot.ind (fun p => h p.1 p.2) x

/-- The map out of `G ⋉_H Y_n` given by a function of `g` and `y`. -/
def inductionLift {n : ℕ} {Z : Type*} (F : G → Y.obj.V.X n → Z)
    (hb : ∀ g g', F g (Y.obj.V.base n) = F g' (Y.obj.V.base n))
    (hm : ∀ g (h : H) y, F (g * h) y = F g (h • y)) : InductionLevel Y n → Z :=
  Quot.lift (fun p => F p.1 p.2) (by
    rintro ⟨g, y⟩ ⟨g', y'⟩ (⟨h₁, h₂⟩ | ⟨k, h, y, e₁, e₂⟩)
    · dsimp only at h₁ h₂ ⊢; rw [h₁, h₂]; exact hb g g'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂; exact hm _ _ _)

variable (Y)

/-- The orthogonal spectrum with levels `G ⋉_H Y_n`. -/
def inductionSpectrum : OrthogonalSpectrum.{u} where
  X := InductionLevel Y
  base n := inductionMk 1 (Y.obj.V.base n)
  act n A := inductionLift (fun g y => inductionMk g (Y.obj.V.act n A y))
    (fun g g' => by rw [Y.obj.V.act_base]; exact inductionMk_base n g g')
    fun g h y => by rw [inductionMk_mul]; exact congrArg _ ((Y.obj.ρ h).f_act n A y)
  σ n m k hk := inductionLift (fun g y v => inductionMk g (Y.obj.V.σ n m k hk y v))
    (fun g g' => funext fun v => by rw [Y.obj.V.σ_base]; exact inductionMk_base k g g')
    fun g h y => funext fun v => by
      rw [inductionMk_mul]; exact congrArg _ ((Y.obj.ρ h).f_σ n m k hk y v)
  act_one n := inductionLevel_ind fun g y => congrArg (inductionMk g) (Y.obj.V.act_one n y)
  act_mul n A B := inductionLevel_ind fun g y =>
    congrArg (inductionMk g) (Y.obj.V.act_mul n A B y)
  act_base n A := congrArg (inductionMk 1) (Y.obj.V.act_base n A)
  continuous_act n := (isQuotientMap_inductionMk n).continuous_lift_prod_right
    ((isQuotientMap_inductionMk n).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      ((Y.obj.V.continuous_act n).comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd)))))
  continuous_σ n m k hk := (isQuotientMap_inductionMk n).continuous_lift_prod_left
    ((isQuotientMap_inductionMk k).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((Y.obj.V.continuous_σ n m k hk).comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd))))
  σ_base n m k hk v := congrArg (inductionMk 1) (Y.obj.V.σ_base n m k hk v)
  σ_infty n m k hk := inductionLevel_ind fun g y =>
    (congrArg (inductionMk g) (Y.obj.V.σ_infty n m k hk y)).trans (inductionMk_base k g 1)
  σ_zero n := inductionLevel_ind fun g y => congrArg (inductionMk g) (Y.obj.V.σ_zero n y)
  σ_assoc n m p k l h₁ h₂ := inductionLevel_ind fun g y a b =>
    congrArg (inductionMk g) (Y.obj.V.σ_assoc n m p k l h₁ h₂ y a b)
  σ_equivariant n m k hk A B C hC := inductionLevel_ind fun g y v =>
    congrArg (inductionMk g) (Y.obj.V.σ_equivariant n m k hk A B C hC y v)

variable {Y} {Y' : OrthogonalGSpectrum.{u} H}

/-- The morphism `[g, y] ↦ [g, φ y]`. -/
def inductionSpectrumMap (φ : Y ⟶ Y') : inductionSpectrum Y ⟶ inductionSpectrum Y' where
  f n := inductionLift (fun g y => inductionMk g (φ.hom.hom.f n y))
    (fun g g' => by rw [φ.hom.hom.f_base]; exact inductionMk_base n g g')
    fun g h y => by rw [inductionMk_mul, gSpectrumHom_smul]
  continuous_f n := (isQuotientMap_inductionMk n).continuous_iff.2
    ((isQuotientMap_inductionMk n).continuous.comp
      (continuous_fst.prodMk ((φ.hom.hom.continuous_f n).comp continuous_snd)))
  f_base n := congrArg (inductionMk 1) (φ.hom.hom.f_base n)
  f_act n A := inductionLevel_ind fun g y => congrArg (inductionMk g) (φ.hom.hom.f_act n A y)
  f_σ n m k hk := inductionLevel_ind fun g y v =>
    congrArg (inductionMk g) (φ.hom.hom.f_σ n m k hk y v)

variable (Y) [IsTopologicalGroup G]

/-- Left translation `[g', y] ↦ [g g', y]` on `G ⋉_H Y`. -/
def inductionTranslation (g : G) : inductionSpectrum Y ⟶ inductionSpectrum Y where
  f n := inductionLift (fun g' y => inductionMk (g * g') y) (fun _ _ => inductionMk_base n _ _)
    fun g' h y => by rw [← mul_assoc, inductionMk_mul]
  continuous_f n := (isQuotientMap_inductionMk n).continuous_iff.2
    ((isQuotientMap_inductionMk n).continuous.comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd))
  f_base n := inductionMk_base n _ _
  f_act n A := inductionLevel_ind fun _ _ => rfl
  f_σ n m k hk := inductionLevel_ind fun _ _ _ => rfl

variable [LocallyCompactSpace G]

/-- The induced orthogonal `G`-spectrum `G ⋉_H Y`, with level `n` the balanced product `G ⋉_H Y_n`
and `G` acting by left translation. -/
def inducedSpectrum : OrthogonalGSpectrum.{u} G where
  obj :=
    { V := inductionSpectrum Y
      ρ :=
        { toFun := inductionTranslation Y
          map_one' := spectrumHom_ext fun _ => inductionLevel_ind fun g y =>
            congrArg (inductionMk · y) (one_mul g)
          map_mul' g g' := spectrumHom_ext fun _ => inductionLevel_ind fun k y =>
            congrArg (inductionMk · y) (mul_assoc g g' k) } }
  property n := (isQuotientMap_inductionMk n).continuous_lift_prod_right
    ((isQuotientMap_inductionMk n).continuous.comp ((continuous_fst.mul
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))

variable (H)

/-- The induction functor `G ⋉_H -` from orthogonal `H`-spectra to orthogonal `G`-spectra. -/
def induction : OrthogonalGSpectrum.{u} H ⥤ OrthogonalGSpectrum.{u} G where
  obj Y := inducedSpectrum Y
  map φ := ObjectProperty.homMk ⟨inductionSpectrumMap φ, fun _ => spectrumHom_ext fun _ =>
    inductionLevel_ind fun _ _ => rfl⟩
  map_id _ := gSpectrumHom_ext fun _ => inductionLevel_ind fun _ _ => rfl
  map_comp _ _ := gSpectrumHom_ext fun _ => inductionLevel_ind fun _ _ => rfl

variable {H}

/-- The restriction `y ↦ F [1, y]` of a morphism `F : G ⋉_H Y → X`. -/
def inductionRestrict {X : OrthogonalGSpectrum.{u} G} (F : inducedSpectrum Y ⟶ X) :
    Y ⟶ (OrthogonalGSpectrum.restrict H).obj X :=
  ObjectProperty.homMk
    ⟨{ f n y := F.hom.hom.f n (inductionMk 1 y)
       continuous_f n := (F.hom.hom.continuous_f n).comp
         ((isQuotientMap_inductionMk n).continuous.comp (continuous_const.prodMk continuous_id))
       f_base n := F.hom.hom.f_base n
       f_act n A y := F.hom.hom.f_act n A (inductionMk 1 y)
       f_σ n m k hk y v := F.hom.hom.f_σ n m k hk (inductionMk 1 y) v },
     fun h => spectrumHom_ext fun n y => by
      have e : inductionMk (Y := Y) 1 (h • y) = inductionMk ((h : G) * 1) y := by
        rw [← inductionMk_mul, one_mul, mul_one]
      exact (congrArg (F.hom.hom.f n) e).trans (gSpectrumHom_smul F n (h : G) (inductionMk 1 y))⟩

/-- The extension `[g, y] ↦ g φ(y)` of a morphism `φ` from `Y` to the restriction of `X`. -/
def inductionExtend {X : OrthogonalGSpectrum.{u} G}
    (φ : Y ⟶ (OrthogonalGSpectrum.restrict H).obj X) : inducedSpectrum Y ⟶ X :=
  ObjectProperty.homMk
    ⟨{ f n := inductionLift (fun g y => (X.obj.ρ g).f n (φ.hom.hom.f n y))
         (fun g g' => by
           rw [φ.hom.hom.f_base]
           exact ((X.obj.ρ g).f_base n).trans ((X.obj.ρ g').f_base n).symm)
         fun g h y => by rw [gSpectrumHom_smul φ, map_mul]; rfl
       continuous_f n := (isQuotientMap_inductionMk n).continuous_iff.2 ((X.property n).comp
         (continuous_fst.prodMk ((φ.hom.hom.continuous_f n).comp continuous_snd)))
       f_base n := (congrArg ((X.obj.ρ 1).f n) (φ.hom.hom.f_base n)).trans ((X.obj.ρ 1).f_base n)
       f_act n A := inductionLevel_ind fun g y =>
         (congrArg ((X.obj.ρ g).f n) (φ.hom.hom.f_act n A y)).trans ((X.obj.ρ g).f_act n A _)
       f_σ n m k hk := inductionLevel_ind fun g y v =>
         (congrArg ((X.obj.ρ g).f k) (φ.hom.hom.f_σ n m k hk y v)).trans
           ((X.obj.ρ g).f_σ n m k hk _ v) },
     fun g => spectrumHom_ext fun n => inductionLevel_ind fun g' y =>
      mul_smul g g' (show X.obj.V.X n from φ.hom.hom.f n y)⟩

variable (H)

/-- Induction is left adjoint to restriction. -/
def inductionAdjunction : induction.{u} H ⊣ OrthogonalGSpectrum.restrict.{u} H :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y X =>
        { toFun := inductionRestrict Y
          invFun := inductionExtend Y
          left_inv := fun F => gSpectrumHom_ext fun n => inductionLevel_ind fun g y =>
            (gSpectrumHom_smul F n g (inductionMk 1 y)).symm.trans
              (congrArg (fun k => F.hom.hom.f n (inductionMk k y)) (mul_one g))
          right_inv := fun φ => gSpectrumHom_ext fun n y =>
            one_smul G (show X.obj.V.X n from φ.hom.hom.f n y) }
      homEquiv_naturality_left_symm := fun _ _ => gSpectrumHom_ext fun _ =>
        inductionLevel_ind fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => gSpectrumHom_ext fun _ _ => rfl }

end ComplementaryLemmas
