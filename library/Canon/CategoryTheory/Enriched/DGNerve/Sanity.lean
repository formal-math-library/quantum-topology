import Canon.CategoryTheory.Enriched.DGNerve
import Mathlib.Algebra.Algebra.Bilinear

universe w u

namespace DGNerveSanity

open CategoryTheory DGNerve

theorem nLaws_holds : NLaws := nLaws

noncomputable def truncData_built : TruncData := truncData

theorem truncLaws_holds : TruncLaws truncData := laxLaws.laws

theorem laxLaws_holds : LaxLaws truncData := laxLaws

theorem dgLaws_holds (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{0} k C] :
    DGLaws k C :=
  dgLaws k C

theorem cDeltaLaws_holds (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{0} k C] :
    CDeltaLaws k truncData laxLaws (dgLaws k C) :=
  cDeltaLaws k truncData laxLaws (dgLaws k C)

theorem underlyingLaws_holds (k : Type w) [CommRing k] (C : Type u)
    [EnrichedDGCategory.{0} k C] :
    UnderlyingLaws k truncData laxLaws (dgLaws k C) :=
  underlyingLaws k C

@[reducible] noncomputable def laurentFlat : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

@[instance_reducible]
noncomputable def laurentFlatDG : EnrichedDGCategory.{0} ℤ PUnit.{1} where
  hom _ _ := laurentFlat
  comp _ _ _ _ := LinearMap.mul ℤ ℤ
  id _ := (1 : ℤ)
  leibniz _ _ _ _ _ _ _ _ _ _ g f := by simp
  id_comp _ f := one_mul f
  comp_id _ g := mul_one g
  assoc _ _ _ _ _ _ _ _ _ _ h g f := mul_assoc h g f

theorem dgLaws_laurentFlat : @DGLaws ℤ _ PUnit.{1} laurentFlatDG :=
  @dgLaws ℤ _ PUnit.{1} laurentFlatDG

theorem cDeltaLaws_laurentFlat :
    @CDeltaLaws ℤ _ PUnit.{1} laurentFlatDG truncData laxLaws dgLaws_laurentFlat :=
  @cDeltaLaws ℤ _ PUnit.{1} laurentFlatDG truncData laxLaws dgLaws_laurentFlat

theorem underlyingLaws_laurentFlat :
    @UnderlyingLaws ℤ _ PUnit.{1} laurentFlatDG truncData laxLaws dgLaws_laurentFlat :=
  @underlyingLaws ℤ _ PUnit.{1} laurentFlatDG

end DGNerveSanity
