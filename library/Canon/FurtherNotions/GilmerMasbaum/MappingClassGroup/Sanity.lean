/-
Tests for the extended mapping class group of a surface with coloured banded points.
-/
import Canon.FurtherNotions.GilmerMasbaum.MappingClassGroup
import Canon.WRT.MappingClassOperator.Sanity
import Canon.Lemmas.Bordism.SphereDiffeomorphisms

/-!
# Tests for the extended mapping class group of a surface with banded points

* Every element is the pair `(f, n)` of a diffeomorphism which preserves the banded points and an
  integer.  Two pairs are one element exactly when the integers agree and an isotopy through such
  diffeomorphisms joins the two.
* The product is the gluing of mapping cylinders: the class of `f` followed by `g` with the weight
  of the glued cylinder.  On the torus with the line of its first winding class the Dehn twist `T`
  has `(T, n) * (T, m) = (T ∘ T, n + m - 1)`, and the twists along the two circles do not commute.
* The pairs `(id, n)` are a central copy of the integers, and the fibres of the map to the classes
  are its cosets.
* The group permutes the banded points of each colour.
* The half turn of the sphere which exchanges two points of one colour is not the unit, though
  it is isotopic to the identity when the points are forgotten.
* Without banded points the group is the extended mapping class group of the surface.  On the empty
  surface and on the sphere it is the group of integers, but not on the sphere with two points of
  one colour.
-/

namespace FurtherNotions.GilmerMasbaum.MappingClassGroupSanity

open scoped Manifold ContDiff
open BordismB BordismB.ClosedOrientedManifold Set StatementNotions WRT WRT.MappingClassOperatorSanity

noncomputable section

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- The group structure of the bundle, which the tests below use. -/
local instance : Group (extendedMappingClassGroup P) := (extendedMappingClassGroup P).str

/-- The product of the bundle. -/
local instance : Mul (extendedMappingClassGroup P) := ⟨(extendedMappingClassGroup P).str.mul⟩

/-! ### Elements -/

/-- Isotopy through diffeomorphisms which preserve the banded points is an equivalence relation. -/
theorem isotopic_equivalence : Equivalence (PreservingDiffeo.Isotopic (P := P)) where
  refl f := ⟨fun _ => f, f.1.1.contMDiff.comp contMDiff_snd, rfl, rfl⟩
  symm := by
    rintro _ _ ⟨F, hF, rfl, rfl⟩
    exact ⟨fun t => F (1 - t), hF.comp ((((contDiff_const (c := (1 : ℝ))).sub
      contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd), by simp, by simp⟩
  trans := by
    rintro _ _ _ ⟨F, hF, rfl, rfl⟩ ⟨G, hG, hG₀, rfl⟩
    refine ⟨fun t => (F t).trans ((F 1).symm.trans (G t)),
      hG.comp (contMDiff_fst.prodMk ((F 1).1.1.symm.contMDiff.comp hF)),
      Subtype.ext (OrientedDiffeo.ext fun x => ?_), Subtype.ext (OrientedDiffeo.ext fun x => ?_)⟩
    · show (G 0).1.1 ((F 1).1.1.symm ((F 0).1.1 x)) = (F 0).1.1 x
      rw [hG₀]
      exact (F 1).1.1.apply_symm_apply _
    · show (G 1).1.1 ((F 1).1.1.symm ((F 1).1.1 x)) = (G 1).1.1 x
      rw [(F 1).1.1.symm_apply_apply]

/-- **The elements** are the pairs `(f, n)`: each is one, and two of them agree exactly when the
diffeomorphisms are isotopic through such ones and the integers agree. -/
theorem exists_eq_mk_and_mk_eq_mk_iff :
    (∀ φ : extendedMappingClassGroup P, ∃ (f : PreservingDiffeo P) (n : ℤ),
      φ = (⟨RibbonClass.mk f, n⟩ : extendedMappingClassGroup P)) ∧
    ∀ (f g : PreservingDiffeo P) (n m : ℤ),
      (⟨RibbonClass.mk f, n⟩ : extendedMappingClassGroup P) = ⟨RibbonClass.mk g, m⟩ ↔
        f.Isotopic g ∧ n = m :=
  ⟨by rintro ⟨⟨f⟩, n⟩; exact ⟨f, n, rfl⟩, fun _ _ _ _ =>
    Prod.ext_iff.trans (and_congr_left' (isotopic_equivalence.quot_mk_eq_iff _ _))⟩

/-! ### The product -/

/-- **The product is the gluing of weighted mapping cylinders.**  If the mapping cylinder of `f` of
weight `n` and that of `g` of weight `k` glue to `X`, then `(g, k) * (f, n)` is the class of `f`
followed by `g` with the weight of `X`. -/
theorem mk_mul_mk (f g : PreservingDiffeo P) (n k : ℤ) (X : ExtendedBordismB S S)
    (j₁ j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier)
    (h : ExtendedBordismB.IsGluing { ExtendedBordismB.mappingCylinder f.1.1 f.1.2 with weight := n }
      { ExtendedBordismB.mappingCylinder g.1.1 g.1.2 with weight := k } X j₁ j₂) :
    (⟨RibbonClass.mk g, k⟩ * ⟨RibbonClass.mk f, n⟩ : extendedMappingClassGroup P) =
      ⟨RibbonClass.mk (f.trans g), X.weight⟩ :=
  Prod.ext rfl
    (ExtendedSurfaceMappingClassGroupSanity.mul_eq_of_isGluing_mappingCylinder f.1 g.1 n k X j₁ j₂
      h).2.symm

/-- **A value on the torus.**  On the torus with the line of its first winding class the Dehn twist
`T` has `(T, n) * (T, m) = (T ∘ T, n + m - 1)`. -/
theorem mk_twist_mul_mk_twist (n m : ℤ) :
    (⟨RibbonClass.mk ⟨flatTorusTwist, isPreserved_empty _⟩, n⟩ *
        ⟨RibbonClass.mk ⟨flatTorusTwist, isPreserved_empty _⟩, m⟩ :
        extendedMappingClassGroup (BandedPoints.empty flatTorusOne)) =
      ⟨RibbonClass.mk ⟨flatTorusTwist.trans flatTorusTwist, isPreserved_empty _⟩, n + m - 1⟩ :=
  Prod.ext rfl
    (congrArg Prod.snd (ExtendedSurfaceMappingClassGroupSanity.mk_twist_mul_mk_twist n m) :)

/-- **The second factor acts first.**  On the torus the product of the twists `U` and `T` along the
two circles is the class of `T` followed by `U`, which is not that of `U` followed by `T`. -/
theorem mk_shear_mul_mk_twist (n m : ℤ) :
    ((⟨RibbonClass.mk ⟨flatTorusShear, isPreserved_empty _⟩, n⟩ *
        ⟨RibbonClass.mk ⟨flatTorusTwist, isPreserved_empty _⟩, m⟩ :
        extendedMappingClassGroup (BandedPoints.empty flatTorusOne))).1 =
      RibbonClass.mk ⟨flatTorusTwist.trans flatTorusShear, isPreserved_empty _⟩ ∧
    RibbonClass.mk (P := BandedPoints.empty flatTorusOne)
        ⟨flatTorusTwist.trans flatTorusShear, isPreserved_empty _⟩ ≠
      RibbonClass.mk ⟨flatTorusShear.trans flatTorusTwist, isPreserved_empty _⟩ :=
  ⟨rfl, fun h => mk_flatTorusTwist_trans_flatTorusShear_ne (congrArg RibbonClass.forget h)⟩

/-! ### The extension by the integers -/

/-- The pairs `(id, m)`, as a homomorphism from the integers. -/
def central (P : BandedPoints S) : Multiplicative ℤ →* extendedMappingClassGroup P where
  toFun m := ⟨RibbonClass.mk (PreservingDiffeo.refl P), m.toAdd⟩
  map_one' := rfl
  map_mul' m k := (ribbon_central (P := P) _ (RibbonClass.mk (PreservingDiffeo.refl P), k.toAdd)
    m.toAdd rfl).1.symm

/-- **The extension.**  The pairs `(id, m)` are a central copy of the integers, and two elements
have the same class exactly when they differ by such a pair. -/
theorem central_injective_and_fst_eq_iff :
    Function.Injective (central P) ∧
      (∀ m, central P m ∈ Subgroup.center (extendedMappingClassGroup P)) ∧
      ∀ φ ψ : extendedMappingClassGroup P, φ.1 = ψ.1 ↔ ∃ m, φ = central P m * ψ := by
  have key (m : Multiplicative ℤ) (φ : extendedMappingClassGroup P) :
      central P m * φ = ⟨φ.1, m.toAdd + φ.2⟩ ∧ φ * central P m = ⟨φ.1, m.toAdd + φ.2⟩ :=
    ribbon_central (central P m) φ m.toAdd rfl
  refine ⟨fun m k h => (congrArg Prod.snd h :), fun m => Subgroup.mem_center_iff.2 fun φ =>
    (key m φ).2.trans (key m φ).1.symm, fun φ ψ => ⟨fun h => ⟨.ofAdd (φ.2 - ψ.2), ?_⟩, ?_⟩⟩
  · exact (key _ ψ).1.symm ▸ Prod.ext h (sub_add_cancel φ.2 ψ.2).symm
  · rintro ⟨m, rfl⟩
    exact (congrArg Prod.fst (key m ψ).1 :)

/-! ### The banded points -/

/-- **The banded points count.**  On the sphere with two points of one colour the half turn which
exchanges them gives an element other than the unit, which becomes the unit when the points are
forgotten. -/
theorem exists_forget_eq_ne_one (a : ℕ) :
    ∃ φ : extendedMappingClassGroup (SpherePoints.points fun _ => a),
      RibbonExtendedClass.forget φ = 1 ∧ φ ≠ 1 :=
  exists_forget_eq_mk_ne a

/-- **The action on the points.**  The group permutes the banded points of each colour: the pair
`(f, n)` acts as `f` on the first ends of their intervals. -/
theorem exists_perm (P : BandedPoints S) :
    ∃ π : extendedMappingClassGroup P →* Equiv.Perm (Fin P.count),
      ∀ (f : PreservingDiffeo P) (n : ℤ) (i : Fin P.count),
        P.colour (π ⟨RibbonClass.mk f, n⟩ i) = P.colour i ∧
          P.interval (π ⟨RibbonClass.mk f, n⟩ i) (-1) = f.1.1 (P.interval i (-1)) := by
  have hi : Function.Injective fun i => P.interval i (-1) := fun i j h =>
    (P.interval_injective i j (-1) (by simp) (-1) (by simp) h).1
  have key (φ : extendedMappingClassGroup P) : ∃ σ : Equiv.Perm (Fin P.count),
      ∀ (f : PreservingDiffeo P), RibbonClass.mk f = φ.1 → ∀ i, P.colour (σ i) = P.colour i ∧
        P.interval (σ i) (-1) = f.1.1 (P.interval i (-1)) := by
    obtain ⟨⟨f⟩, n⟩ := φ
    obtain ⟨σ, hc, hσ⟩ := f.2
    exact ⟨σ, fun g hg i => ⟨hc i, (hσ i).2.symm.trans (ribbonClass_start hg.symm i)⟩⟩
  choose π hπ using key
  refine ⟨MonoidHom.mk' π fun φ ψ => ?_, fun f n i => hπ _ f rfl i⟩
  obtain ⟨⟨g⟩, k⟩ := φ
  obtain ⟨⟨f⟩, n⟩ := ψ
  refine Equiv.ext fun i => hi ?_
  refine (hπ _ (f.trans g) rfl i).2.trans ?_
  refine Eq.trans ?_ (hπ _ g rfl _).2.symm
  exact congrArg g.1.1 (hπ _ f rfl i).2.symm

/-! ### No points -/

/-- **Without banded points** the group is the extended mapping class group of the surface. -/
theorem exists_mulEquiv_extendedMorphism (S : ExtendedSurface) :
    ∃ e : extendedMappingClassGroup (BandedPoints.empty S) ≃* S.extendedMappingClassGroup,
      ∀ (f : PreservingDiffeo (BandedPoints.empty S)) (n : ℤ),
        e ⟨RibbonClass.mk f, n⟩ = ⟨IsotopyClass.mk f.1, n⟩ :=
  ⟨MulEquiv.mk' (Equiv.ofBijective _ forget_bijective_empty.1) forget_bijective_empty.2,
    fun _ _ => rfl⟩

/-- **The empty surface** has the group of integers. -/
theorem nonempty_mulEquiv_int :
    Nonempty (extendedMappingClassGroup (BandedPoints.empty ExtendedSurface.empty) ≃*
      Multiplicative ℤ) :=
  (exists_mulEquiv_extendedMorphism _).elim fun e _ =>
    ⟨e.trans ExtendedSurfaceMappingClassGroupSanity.emptyMulEquiv⟩

/-- **The sphere** has the group of integers.  With two banded points of one colour it has not: the
half turn which exchanges them is an element other than the unit which becomes the unit when they
are forgotten. -/
theorem sphere_mulEquiv_int (a : ℕ) :
    Nonempty (extendedMappingClassGroup (BandedPoints.empty SpherePoints.sphereSurface) ≃*
        Multiplicative ℤ) ∧
      IsEmpty (extendedMappingClassGroup (SpherePoints.points fun _ => a) ≃*
        Multiplicative ℤ) := by
  refine ⟨⟨(MulEquiv.ofBijective (central _) ⟨central_injective_and_fst_eq_iff.1, fun φ =>
    ⟨.ofAdd φ.2, forget_bijective_empty.1.1
      (Prod.ext (subsingleton_isotopyClass_sphere.elim _ _) rfl)⟩⟩).symm⟩, ⟨fun e => ?_⟩⟩
  obtain ⟨φ, h, hφ⟩ := exists_forget_eq_ne_one a
  let u := MonoidHom.mk' RibbonExtendedClass.forget
    (RibbonExtendedClass.forget_mul (P := SpherePoints.points fun _ => a))
  have key : φ ^ (e (central _ (.ofAdd 1))).toAdd = central _ (e φ) :=
    e.injective ((map_zpow e φ _).trans ((congrArg Multiplicative.ofAdd (mul_comm _ _)).trans
      (MonoidHom.apply_mint _ (e.toMonoidHom.comp (central _)) (e φ)).symm))
  have hu := congrArg u key
  rw [map_zpow, show u φ = 1 from h, one_zpow] at hu
  exact hφ ((map_eq_one_iff e e.injective).1 (congrArg Prod.snd hu).symm)

end

end FurtherNotions.GilmerMasbaum.MappingClassGroupSanity
