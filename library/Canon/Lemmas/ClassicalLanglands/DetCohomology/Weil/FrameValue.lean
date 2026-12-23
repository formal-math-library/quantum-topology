import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.TwistFinite
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.HomComp
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Overlap
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.RatioHom

/-!
# The values of the ratio of a map of twists in its frames

The ratio of a map in any frame of its cokernels, on whichever chart, is one and the same unit
and is carried by every change of base. Near each prime of the base, frames exist after inverting
a function.

## Main statements

* `DetCohomology.Weil.Map.IsFrameRatio.eq`, `DetCohomology.Weil.Map.IsFrameRatio.map`.
* `DetCohomology.Weil.Map.exists_isFrameRatio_near`.
-/

open Module

universe u

namespace DetCohomology.Weil

variable {R : Type u} [CommRing R] {P : Type u} [CommRing P] [Algebra R P] {r : ℕ}
  {Q : Charts R P} {E : Bundle Q r}

/-- The resolutions of the sources and targets of the twists of a map. -/
abbrev MapResolutions (L L₂ : Twisted E) : Type u :=
  Resolutions L.dX L₂.dX L.dY L₂.dY L.dZ L₂.dZ

namespace Map

variable {L L₂ : Twisted E} (f : Map L L₂) (A : MapResolutions L L₂)

/-- The scalar is the ratio of the map in some frame of its cokernels and basis of the functions
on the divisor. -/
def IsFrameRatio (v : R) : Prop :=
  (∃ (hf : f.Good₀) (d : ℕ) (F : CokernelFrame f.σ E.E₁ L.Y₁ L₂.Y₁)
      (b : Basis (Fin d) R (Q.infty.ring ⧸ f.σ.ideal L.Y₁ L₂.Y₁)),
      frameRatio (f.clsX₀ hf) (f.clsY₀ hf) (f.clsZ₀ hf) L₂.cover₁ A F b = v) ∨
    ∃ (hf : f.Good₁) (d : ℕ) (F : CokernelFrame f.σ E.E₀ L.Y₀ L₂.Y₀)
      (b : Basis (Fin d) R (Q.zero.ring ⧸ f.σ.ideal L.Y₀ L₂.Y₀)),
      frameRatio (f.clsX₁ hf) (f.clsY₁ hf) (f.clsZ₁ hf) L₂.cover₀ A F b = v

variable {f A}

namespace IsFrameRatio

/-- All frames, on either chart, give the same scalar. -/
theorem eq {v v' : R} (h : f.IsFrameRatio A v) (h' : f.IsFrameRatio A v') : v = v' := by
  rcases h with ⟨hf, d, F, b, rfl⟩ | ⟨hf, d, F, b, rfl⟩ <;>
    rcases h' with ⟨hf', d', F', b', rfl⟩ | ⟨hf', d', F', b', rfl⟩
  · exact frameRatio_eq _ _ _ _ A F F' b b'
  · exact f.frameRatio₀_eq_frameRatio₁ hf hf' A F b F' b'
  · exact (f.frameRatio₀_eq_frameRatio₁ hf' hf A F' b' F b).symm
  · exact frameRatio_eq _ _ _ _ A F F' b b'

theorem isUnit {v : R} (h : f.IsFrameRatio A v) : IsUnit v := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact isUnit_ratio _ _ _ _ _ _

/-- The scalar changes with the resolutions by their transition scalars. -/
theorem change {A' : MapResolutions L L₂} {v v' : R} (h : f.IsFrameRatio A v)
    (h' : f.IsFrameRatio A' v') :
    v * ((transition A.aL A'.aL * transition A'.bL A.bL) ^ r *
        (transition A.aK A'.aK * transition A'.bK A.bK)) =
      v' * ((transition A.aE A'.aE * transition A'.bE A.bE) *
        (transition A.aL A'.aL * transition A'.bL A.bL)) := by
  rcases h with ⟨hf, d, F, b, rfl⟩ | ⟨hf, d, F, b, rfl⟩
  · rw [← eq (A := A') (Or.inl ⟨hf, d, F, b, rfl⟩) h']
    exact ratio_change _ _ _ A A' b _
  · rw [← eq (A := A') (Or.inr ⟨hf, d, F, b, rfl⟩) h']
    exact ratio_change _ _ _ A A' b _

theorem congr {A' : MapResolutions L L₂} {v : R} (h : f.IsFrameRatio A v)
    (h₁ : transition A.aE A'.aE = 1) (h₂ : transition A'.bE A.bE = 1)
    (h₃ : transition A.aL A'.aL = 1) (h₄ : transition A'.bL A.bL = 1)
    (h₅ : transition A.aK A'.aK = 1) (h₆ : transition A'.bK A.bK = 1) :
    f.IsFrameRatio A' v := by
  rcases h with ⟨hf, d, F, b, rfl⟩ | ⟨hf, d, F, b, rfl⟩
  · exact Or.inl ⟨hf, d, F, b, by
      simpa [frameRatio, h₁, h₂, h₃, h₄, h₅, h₆] using
        (ratio_change (f.clsX₀ hf) (f.clsY₀ hf) (f.clsZ₀ hf) A A' b (F.frames L₂.cover₁)).symm⟩
  · exact Or.inr ⟨hf, d, F, b, by
      simpa [frameRatio, h₁, h₂, h₃, h₄, h₅, h₆] using
        (ratio_change (f.clsX₁ hf) (f.clsY₁ hf) (f.clsZ₁ hf) A A' b (F.frames L₂.cover₀)).symm⟩

section BaseChange

variable {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P'] [Algebra S P']
  [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r}
  {g : Bundle.Hom h E E'} {L' L₂' : Twisted E'} {m : Twisted.Hom g L L'}
  {m₂ : Twisted.Hom g L₂ L₂'} {f' : Map L' L₂'}

/-- The scalar is carried by every change of base. -/
theorem map (hc : Map.Comm m m₂ f f') {v : R} (hv : f.IsFrameRatio A v) :
    f'.IsFrameRatio (A.baseChange m m₂) (algebraMap R S v) := by
  rcases hv with ⟨hf, d, F, b, rfl⟩ | ⟨hf, d, F, b, rfl⟩
  · have hb := hc.chartHom₁.isBaseChange_mapQuot Q.infty rfl L₂.cover₁
    exact Or.inl ⟨hc.good₀ hf, d, hc.chartHom₁.mapFrame F, hb.basis b,
      (hc.algebraMap_frameRatio₀ A hf _ F b _ fun i ↦ hb.basis_apply b i).symm⟩
  · have hb := hc.chartHom₀.isBaseChange_mapQuot Q.zero rfl L₂.cover₀
    exact Or.inr ⟨hc.good₁ hf, d, hc.chartHom₀.mapFrame F, hb.basis b,
      (hc.algebraMap_frameRatio₁ A hf _ F b _ fun i ↦ hb.basis_apply b i).symm⟩

end BaseChange

end IsFrameRatio

end Map

section Triangle

variable {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
  [IsScalarTower R S T] {P' P'' : Type u} [CommRing P'] [Algebra S P'] [Algebra R P']
  [IsScalarTower R S P'] [CommRing P''] [Algebra T P''] [Algebra S P''] [Algebra R P'']
  [IsScalarTower R T P''] [IsScalarTower S T P''] [IsScalarTower R S P'']
  {Q' : Charts S P'} {Q'' : Charts T P''} {h : Q.Hom S Q'} {h' : Q'.Hom T Q''} {h'' : Q.Hom T Q''}
  {E' : Bundle Q' r} {E'' : Bundle Q'' r} {g : Bundle.Hom h E E'} {g' : Bundle.Hom h' E' E''}
  {g'' : Bundle.Hom h'' E E''} {L L₂ : Twisted E} {L' L₂' : Twisted E'} {L'' L₂'' : Twisted E''}

/-- The change of base `m''` is, on sections, `m` followed by `m'`. -/
structure Twisted.Hom.IsComp (m : Twisted.Hom g L L') (m' : Twisted.Hom g' L' L'')
    (m'' : Twisted.Hom g'' L L'') : Prop where
  Y : ∀ x, m'.mapY.toLin (m.mapY.toLin x) = m''.mapY.toLin x
  X : ∀ x, m'.mapX.toLin (m.mapX.toLin x) = m''.mapX.toLin x
  Z : ∀ x, m'.mapZ.toLin (m.mapZ.toLin x) = m''.mapZ.toLin x

theorem Twisted.Hom.isComp_comp (m : Twisted.Hom g L L') (m' : Twisted.Hom g' L' L'') :
    IsComp m m' (m.comp m') :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable {m : Twisted.Hom g L L'} {m' : Twisted.Hom g' L' L''} {m'' : Twisted.Hom g'' L L''}
  {m₂ : Twisted.Hom g L₂ L₂'} {m₂' : Twisted.Hom g' L₂' L₂''} {m₂'' : Twisted.Hom g'' L₂ L₂''}

omit [IsScalarTower R S P''] in
theorem Twisted.Hom.IsComp.resX (hm : IsComp m m' m'') (a : Res L.dX) :
    transition (m'.resX (m.resX a)) (m''.resX a) = 1 :=
  haveI := Q.free
  haveI := Q'.free
  haveI := L.cover₀.coverX.projective
  haveI := L'.cover₀.coverX.projective
  transition_baseChange_trans (cech_cechMap _ _) m.isBaseChange_cochainX m.mapX.isBaseChange
    (cech_cechMap _ _) m'.isBaseChange_cochainX m'.mapX.isBaseChange (cech_cechMap _ _)
    m''.isBaseChange_cochainX m''.mapX.isBaseChange
    (fun _ ↦ Prod.ext (Subtype.ext (hm.X _).symm) (Subtype.ext (hm.X _).symm))
    (fun _ ↦ (hm.X _).symm) a

omit [IsScalarTower R S P''] in
theorem Twisted.Hom.IsComp.resY (hm : IsComp m m' m'') (a : Res L.dY) :
    transition (m'.resY (m.resY a)) (m''.resY a) = 1 :=
  haveI := Q.free
  haveI := Q'.free
  haveI := L.cover₀.coverY.projective
  haveI := L'.cover₀.coverY.projective
  transition_baseChange_trans (cech_cechMap _ _) m.isBaseChange_cochainY m.mapY.isBaseChange
    (cech_cechMap _ _) m'.isBaseChange_cochainY m'.mapY.isBaseChange (cech_cechMap _ _)
    m''.isBaseChange_cochainY m''.mapY.isBaseChange
    (fun _ ↦ Prod.ext (Subtype.ext (hm.Y _).symm) (Subtype.ext (hm.Y _).symm))
    (fun _ ↦ (hm.Y _).symm) a

omit [IsScalarTower R S P''] in
theorem Twisted.Hom.IsComp.resZ (hm : IsComp m m' m'') (a : Res L.dZ) :
    transition (m'.resZ (m.resZ a)) (m''.resZ a) = 1 :=
  haveI := Q.free
  haveI := Q'.free
  haveI := L.cover₀.coverZ.projective
  haveI := L'.cover₀.coverZ.projective
  transition_baseChange_trans (cech_cechMap _ _) m.isBaseChange_cochainZ m.mapZ.isBaseChange
    (cech_cechMap _ _) m'.isBaseChange_cochainZ m'.mapZ.isBaseChange (cech_cechMap _ _)
    m''.isBaseChange_cochainZ m''.mapZ.isBaseChange
    (fun _ ↦ Prod.ext (Subtype.ext (hm.Z _).symm) (Subtype.ext (hm.Z _).symm))
    (fun _ ↦ (hm.Z _).symm) a

theorem transition_symm_eq_one {R' M₀ M₁ : Type u} [CommRing R'] [AddCommGroup M₀]
    [AddCommGroup M₁] [Module R' M₀] [Module R' M₁] {d : M₀ →ₗ[R'] M₁} {a b : Res d}
    (h : transition a b = 1) : transition b a = 1 := by
  have := transition_mul a b a
  rwa [transition_self, h, one_mul] at this

omit [IsScalarTower R S P''] in
/-- The scalar is carried along a triangle of changes of base. -/
theorem Map.IsFrameRatio.map_trans {f' : Map L' L₂'} {f'' : Map L'' L₂''}
    (hm : Twisted.Hom.IsComp m m' m'') (hm₂ : Twisted.Hom.IsComp m₂ m₂' m₂'')
    (hc : Map.Comm m' m₂' f' f'') {A : MapResolutions L L₂} {v : S}
    (hv : f'.IsFrameRatio (A.baseChange m m₂) v) :
    f''.IsFrameRatio (A.baseChange m'' m₂'') (algebraMap S T v) :=
  (hv.map hc).congr (hm.resX A.aE) (transition_symm_eq_one (hm₂.resX A.bE)) (hm.resY A.aL)
    (transition_symm_eq_one (hm₂.resY A.bL)) (hm.resZ A.aK)
    (transition_symm_eq_one (hm₂.resZ A.bK))

end Triangle

namespace Map

variable {L L₂ : Twisted E} (f : Map L L₂) (A : MapResolutions L L₂)

/-- Near each prime the ratio has a value over every algebra in which a function not in the prime
is invertible. -/
theorem exists_isFrameRatio_near (hf : f.Good₀ ∨ f.Good₁) (𝔭 : Ideal R) [𝔭.IsPrime] :
    ∃ a ∉ 𝔭, ∀ (S : Type u) [CommRing S] [Algebra R S] (P' : Type u) [CommRing P'] [Algebra S P']
      [Algebra R P'] [IsScalarTower R S P'] (Q' : Charts S P') (h : Q.Hom S Q') (E' : Bundle Q' r)
      (g : Bundle.Hom h E E') (L' L₂' : Twisted E') (m : Twisted.Hom g L L')
      (m₂ : Twisted.Hom g L₂ L₂') (f' : Map L' L₂'), Map.Comm m m₂ f f' →
      IsUnit (algebraMap R S a) → ∃ v, f'.IsFrameRatio (A.baseChange m m₂) v := by
  have := Q.free
  rcases hf with hf | hf
  · have := (f.clsY₀ hf).finite A.aL A.bL
    have := f.σ.projective_cokernel Q.infty rfl L.cover₁ L₂.cover₁
      ((f.isGoodMod₀ hf).2.1.injective Q.zero rfl L.cover₀.coverY) f.mapsTo₁
    have := f.σ.finite_quotient (SY := L.Y₁) L₂.cover₁
    have := f.σ.projective_quotient (SY := L.Y₁) L₂.cover₁
    obtain ⟨b, hb, d, ⟨N⟩⟩ :=
      exists_nearBasis (Q.infty.ring ⧸ f.σ.ideal L.Y₁ L₂.Y₁) 𝔭
    obtain ⟨e, he, ⟨F⟩⟩ := f.σ.exists_nearFrame (SY := L.Y₁) L₂.cover₁ 𝔭
    refine ⟨b * e, (‹𝔭.IsPrime› : 𝔭.IsPrime).mul_notMem hb he, ?_⟩
    intro S _ _ P' _ _ _ _ Q' h E' g L' L₂' m m₂ f' hc hu
    rw [map_mul] at hu
    exact ⟨_, Or.inl ⟨hc.good₀ hf, d, hc.chartHom₁.frame F (isUnit_of_mul_isUnit_right hu),
      N.baseChange (hc.chartHom₁.isBaseChange_mapQuot Q.infty rfl L₂.cover₁)
        (isUnit_of_mul_isUnit_left hu), rfl⟩⟩
  · have := (f.clsY₁ hf).finite A.aL A.bL
    have := f.σ.projective_cokernel Q.zero rfl L.cover₀ L₂.cover₀
      ((f.isGoodMod₁ hf).2.1.injective Q.infty rfl L.cover₁.coverY) f.mapsTo₀
    have := f.σ.finite_quotient (SY := L.Y₀) L₂.cover₀
    have := f.σ.projective_quotient (SY := L.Y₀) L₂.cover₀
    obtain ⟨b, hb, d, ⟨N⟩⟩ :=
      exists_nearBasis (Q.zero.ring ⧸ f.σ.ideal L.Y₀ L₂.Y₀) 𝔭
    obtain ⟨e, he, ⟨F⟩⟩ := f.σ.exists_nearFrame (SY := L.Y₀) L₂.cover₀ 𝔭
    refine ⟨b * e, (‹𝔭.IsPrime› : 𝔭.IsPrime).mul_notMem hb he, ?_⟩
    intro S _ _ P' _ _ _ _ Q' h E' g L' L₂' m m₂ f' hc hu
    rw [map_mul] at hu
    exact ⟨_, Or.inr ⟨hc.good₁ hf, d, hc.chartHom₀.frame F (isUnit_of_mul_isUnit_right hu),
      N.baseChange (hc.chartHom₀.isBaseChange_mapQuot Q.zero rfl L₂.cover₀)
        (isUnit_of_mul_isUnit_left hu), rfl⟩⟩

end Map

end DetCohomology.Weil
