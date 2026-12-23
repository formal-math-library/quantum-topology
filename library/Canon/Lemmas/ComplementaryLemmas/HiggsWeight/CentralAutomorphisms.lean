import Canon.AlgebraicGeometry.Stack.BunG.HiggsHodge
import Canon.Lemmas.ComplementaryLemmas.HiggsForms.ZeroCoefficient
import Canon.Lemmas.ComplementaryLemmas.HiggsWeight.CentralTranslation
import Canon.Lemmas.ComplementaryLemmas.HiggsWeight.LeftTorsor

/-!
# Central automorphisms of Higgs bundles

If the centre of the group scheme `𝒢` acts trivially on the coefficients of the Higgs fields, as it
does in the adjoint representation, then the sections of the centre over `X × T` are automorphisms
of every Higgs bundle over `T`.

## Main results

* `ComplementaryLemmas.HiggsWeight.centralHom`: the automorphism of a section of the centre
* `ComplementaryLemmas.HiggsWeight.exists_isTrivial`: trivial Higgs bundles over every test scheme
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj AddMonObj

namespace ComplementaryLemmas.HiggsWeight

open AlgebraicGeometry

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢]

/-- The automorphism of a torsor over `X × T` given by a central section. -/
def bunTranslation (a : Bun p 𝒢) {z : (Over.pullback p).obj a.base ⟶ 𝒢}
    (hz : z ∈ centreSections 𝒢 ((Over.pullback p).obj a.base)) : a ⟶ a :=
  have := isModHom_translation a.torsor hz
  { base := 𝟙 a.base
    tot := translation a.torsor z
    isPullback := by
      rw [CategoryTheory.Functor.map_id]
      exact IsPullback.of_horiz_isIso ⟨by rw [translation_proj, Category.comp_id]⟩ }

/-- The automorphism of a central section lies over the identity of the test scheme. -/
theorem base_bunTranslation (a : Bun p 𝒢) {z : (Over.pullback p).obj a.base ⟶ 𝒢}
    (hz : z ∈ centreSections 𝒢 ((Over.pullback p).obj a.base)) :
    Bun.Hom.base (bunTranslation a hz) = 𝟙 a.base := rfl

/-- The automorphism of a central section is its translation. -/
theorem tot_bunTranslation (a : Bun p 𝒢) {z : (Over.pullback p).obj a.base ⟶ 𝒢}
    (hz : z ∈ centreSections 𝒢 ((Over.pullback p).obj a.base)) :
    Bun.Hom.tot (bunTranslation a hz) = translation a.torsor z := rfl

/-- The map of test schemes of a composite. -/
theorem base_comp {a b c : Bun p 𝒢} (f : a ⟶ b) (g : b ⟶ c) :
    Bun.Hom.base (f ≫ g) = Bun.Hom.base f ≫ Bun.Hom.base g := rfl

/-- The map of total spaces of a composite. -/
theorem tot_comp {a b c : Bun p 𝒢} (f : a ⟶ b) (g : b ⟶ c) :
    Bun.Hom.tot (f ≫ g) = Bun.Hom.tot f ≫ Bun.Hom.tot g := rfl

/-- The composite of the automorphisms of two central sections. -/
theorem bunTranslation_comp (a : Bun p 𝒢) {z w : (Over.pullback p).obj a.base ⟶ 𝒢}
    (hz : z ∈ centreSections 𝒢 ((Over.pullback p).obj a.base))
    (hw : w ∈ centreSections 𝒢 ((Over.pullback p).obj a.base)) :
    bunTranslation a hz ≫ bunTranslation a hw = bunTranslation a (mul_mem hw hz) := by
  refine Bun.Hom.ext ?_ ?_
  · rw [base_comp, base_bunTranslation, base_bunTranslation, base_bunTranslation, Category.comp_id]
  · rw [tot_comp, tot_bunTranslation, tot_bunTranslation, tot_bunTranslation]
    exact translation_comp a.torsor z w

variable {A : HiggsCoefficient p 𝒢}

/-- The automorphisms of a Higgs bundle over `T` that are translations by central sections over
`X × T`. -/
def centralSubgroup (a : HiggsStack p A) : Subgroup (Aut a) where
  carrier := {e | Bun.Hom.base e.hom.1 = 𝟙 a.toBun.base ∧
    ∃ z ∈ centreSections 𝒢 ((Over.pullback p).obj a.toBun.base),
      Bun.Hom.tot e.hom.1 = translation a.toBun.torsor z}
  mul_mem' {e f} he hf := by
    obtain ⟨he, z, hz, hz'⟩ := he
    obtain ⟨hf, w, hw, hw'⟩ := hf
    refine ⟨?_, z * w, mul_mem hz hw, ?_⟩
    · change Bun.Hom.base (f.hom.1 ≫ e.hom.1) = _
      rw [base_comp, he, hf, Category.comp_id]
    · change Bun.Hom.tot (f.hom.1 ≫ e.hom.1) = _
      rw [tot_comp, hz', hw']
      exact translation_comp a.toBun.torsor w z
  one_mem' := ⟨rfl, 1, one_mem _, (translation_one a.toBun.torsor).symm⟩
  inv_mem' {e} he := by
    obtain ⟨he, z, hz, hz'⟩ := he
    have h : e.hom.1 ≫ e.inv.1 = 𝟙 a.toBun := congrArg Subtype.val e.hom_inv_id
    refine ⟨?_, z⁻¹, inv_mem hz, ?_⟩
    · have h1 := congrArg Bun.Hom.base h
      rw [base_comp, he, Category.id_comp] at h1
      exact h1
    · have h1 := congrArg Bun.Hom.tot h
      rw [tot_comp, hz'] at h1
      rw [← cancel_epi (translation a.toBun.torsor z), translation_comp, inv_mul_cancel,
        translation_one]
      exact h1

variable (A) in
/-- The centre of `𝒢` acts trivially on the coefficients. -/
def CentreActsTrivially : Prop :=
  ∀ ⦃T : Over X⦄ (z : T ⟶ 𝒢) (_ : z ∈ centreSections 𝒢 T) (x : T ⟶ A.tot), z • x = x

/-- A central section over `X × T` as an endomorphism of a Higgs bundle over `T`. -/
def higgsTranslation (hA : CentreActsTrivially A) (a : HiggsStack p A)
    (z : centreSections 𝒢 ((Over.pullback p).obj a.toBun.base)) : a ⟶ a :=
  ⟨bunTranslation a.toBun z.2, by
    change ((a.toBun.torsor.proj ≫ z.1) • 𝟙 _) ≫ a.sec = a.sec
    rw [IsModHom.map_smul, Category.id_comp]
    exact hA _ (comp_mem_centreSections _ z.2) _⟩

/-- The composite of the endomorphisms of two central sections. -/
theorem higgsTranslation_comp (hA : CentreActsTrivially A) (a : HiggsStack p A)
    (z w : centreSections 𝒢 ((Over.pullback p).obj a.toBun.base)) :
    higgsTranslation hA a z ≫ higgsTranslation hA a w = higgsTranslation hA a (w * z) :=
  Subtype.ext (bunTranslation_comp a.toBun z.2 w.2)

/-- The endomorphism of the section `1`. -/
theorem higgsTranslation_one (hA : CentreActsTrivially A) (a : HiggsStack p A) :
    higgsTranslation hA a 1 = 𝟙 a :=
  Subtype.ext (Bun.Hom.ext rfl (translation_one _))

/-- The central sections over `X × T` as automorphisms of a Higgs bundle over `T`. -/
def centralHom (hA : CentreActsTrivially A) (a : HiggsStack p A) :
    centreSections 𝒢 ((Over.pullback p).obj a.toBun.base) →* Aut a where
  toFun z := ⟨higgsTranslation hA a z, higgsTranslation hA a z⁻¹,
    by rw [higgsTranslation_comp, inv_mul_cancel, higgsTranslation_one],
    by rw [higgsTranslation_comp, mul_inv_cancel, higgsTranslation_one]⟩
  map_one' := Iso.ext (higgsTranslation_one hA a)
  map_mul' z w := Iso.ext (higgsTranslation_comp hA a w z).symm

/-- Different central sections are different automorphisms. -/
theorem centralHom_injective (hA : CentreActsTrivially A) (a : HiggsStack p A) :
    Function.Injective (centralHom hA a) := fun _ _ h =>
  Subtype.ext (translation_injective a.toBun.torsor
    (congrArg (fun e : Aut a => Bun.Hom.tot e.hom.1) h))

/-- The automorphisms given by central sections are the translations by them. -/
theorem range_centralHom (hA : CentreActsTrivially A) (a : HiggsStack p A) :
    (centralHom hA a).range = centralSubgroup a := by
  ext e
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨rfl, z.1, z.2, rfl⟩
  · rintro ⟨he, z, hz, hz'⟩
    exact ⟨⟨z, hz⟩, Iso.ext (Subtype.ext (Bun.Hom.ext he.symm hz'.symm))⟩

/-- If the centre acts trivially on the coefficients, the translations of a Higgs bundle over `T`
by central sections are the group of the sections of the centre over `X × T`. -/
def centralEquiv (hA : CentreActsTrivially A) (a : HiggsStack p A) :
    centralSubgroup a ≃* centreSections 𝒢 ((Over.pullback p).obj a.toBun.base) :=
  ((MonoidHom.ofInjective (centralHom_injective hA a)).trans
    (MulEquiv.subgroupCongr (range_centralHom hA a))).symm

variable (A) in
/-- The zero map to the coefficients is equivariant. -/
theorem isModHom_zero (P : Over X) [ModObj 𝒢 P] : IsModHom 𝒢 (toUnit P ≫ ζ[A.tot]) where
  smul_hom := by
    change _ = 𝒢 ◁ (toUnit P ≫ ζ[A.tot]) ≫ _
    rw [whiskerLeft_comp, Category.assoc, A.smul_zero, ← Category.assoc, ← Category.assoc]
    congr 1
    exact toUnit_unique _ _

variable (p A) in
/-- For `𝒢` flat and locally of finite presentation, every test scheme carries a torsor with a
section and Higgs field `0`. -/
theorem exists_trivial [Flat 𝒢.hom] [LocallyOfFinitePresentation 𝒢.hom] (T : Over S) :
    ∃ a : HiggsStack p A, a.toBun.base = T ∧ (∃ s : (Over.pullback p).obj a.toBun.base ⟶
      a.toBun.torsor.tot, s ≫ a.toBun.torsor.proj = 𝟙 _) ∧ a.sec = toUnit _ ≫ ζ[A.tot] := by
  obtain ⟨P, s, hs⟩ := exists_section 𝒢 ((Over.pullback p).obj T)
  have := isModHom_zero A P.tot
  exact ⟨{ toBun := ⟨T, P⟩, sec := toUnit _ ≫ ζ[A.tot] }, rfl, ⟨s, hs⟩, rfl⟩

variable (𝒢) in
/-- For the point as curve there are no differentials, and the coefficients are `0`. -/
abbrev zeroCoefficient : HiggsCoefficient (𝟙 X) 𝒢 := HiggsForms.zeroCoefficient (𝟙 X) 𝒢

variable (𝒢) in
/-- The centre acts trivially on the coefficients `0`. -/
theorem centreActsTrivially_zeroCoefficient : CentreActsTrivially (zeroCoefficient 𝒢) :=
  fun _ _ _ _ => toUnit_unique _ _

end ComplementaryLemmas.HiggsWeight
