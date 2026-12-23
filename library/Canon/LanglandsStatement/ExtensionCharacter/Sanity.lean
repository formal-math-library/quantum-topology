import Canon.LanglandsStatement.ExtensionCharacter
import Canon.Lemmas.ClassicalLanglands.CanonicalBundle.Line
import Canon.Lemmas.ClassicalLanglands.CanonicalBundle.LineRoot
import Canon.Lemmas.LanglandsStatement.GLTwoRootCoordinateUnique
import Canon.Lemmas.LanglandsStatement.MultiplicativePinning
import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionCharacter
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusCase
import Canon.Lemmas.FurtherNotions.BorelBundle.FixedTorusTwist
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.Separation
import Canon.Lemmas.SatakeTheory.ArcOrbits.TorusSeries
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Tests of the character given by extension classes

* A coordinate exists only for a simple root, is not zero, and for `GL₂` is `q / r` on the upper
  triangular matrices and nothing else; adding `1 - p / r` keeps the crossed law and breaks the
  normalisation on the torus.
* The form `dt / t` exists at every closed point of a curve, has the residue one and spans
  `H¹(C, ω)`. The class of an extension is that of the form by which two lifts of `1` differ, in
  multiples of `dt / t`: the residue of the form.
* For a reductive group a point of `Bun_{N,F}` has exactly one class at each simple root, and none
  at other characters. It is zero exactly if the extension splits, as it does if the Borel bundle
  has a section, and is natural in the point. Every family of numbers is the family of classes of a
  point. For `GL₂` each number is the class of exactly one isomorphism class of points over `k`.
* For `F = ρ(ω)` there is exactly one character, for example for `GL₂` on the projective line.  The
  characters for two identifications of `F` with `ρ(ω)` are carried to each other by a point of the
  torus, so the choice of the identification is harmless, and a character to its negative.
  The negative of a character for one identification is no character for it.
* A character is a linear function of the classes and depends on every simple root: it takes all
  values where the extensions at the other simple roots split.
* For `GL₂` no constant is a character, and on the projective line there is none if the line of the
  root is trivial. A group without simple roots has the zero character and no other.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands HopfAlgebra
open AlgebraicGeometry.Scheme.Modules (sectionRes structureModule tensorObj)

namespace LanglandsStatement.ExtensionCharacterSanity

section Coordinate

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}
  {α : X} {ξ a : H ⧸ P.borel}

/-- Only simple roots have coordinates. -/
theorem mem_simpleRoots (h : IsSimpleRootCoordinate P α ξ a) : α ∈ P.simpleRoots := by
  rw [← P.rootVector_ne_zero_iff]
  intro h0
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a
  have h1 := h.coordinate_rootVector b hb
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- The coordinate is not zero. -/
theorem not_isSimpleRootCoordinate_zero : ¬ IsSimpleRootCoordinate P α ξ 0 := fun h => by
  have h1 := h.coordinate_rootVector 0 (map_zero _)
  rw [map_zero] at h1
  exact zero_ne_one h1

/-- The functions determine the root. -/
theorem root_eq {β : X} {b : H ⧸ P.borel} (h : IsSimpleRootCoordinate P α ξ a)
    (h' : IsSimpleRootCoordinate P β ξ b) : α = β :=
  AddMonoidAlgebra.single_left_inj (one_ne_zero (α := k)) |>.1
    (h.character_torus.symm.trans h'.character_torus)

end Coordinate

section CoordinateGLTwo

open GLTwoBorelTorus

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- On the upper triangular matrices of `GL₂` the functions are `p / r` and `q / r`. -/
theorem isSimpleRootCoordinate_glTwo :
    IsSimpleRootCoordinate (rootPinning k) ((1, -1) : ℤ × ℤ) (rootChar k) (rootCoord k) where
  comul_character := comul_rootChar k
  character_torus := torus_rootChar k
  comul_coordinate := comul_rootCoord k
  coordinate_torus := torus_rootCoord k
  coordinate_rootVector b hb := by
    have h0 : (rootPinning k).rootVector ((1, -1) : ℤ × ℤ) = unitTangent 0 1 := by
      simp [rootPinning]
    rw [h0]
    exact toForm_rootCoord k hb

/-- For `GL₂` there are no other functions of the simple root. -/
theorem eq_of_isSimpleRootCoordinate_glTwo {ξ a : G k ⧸ (rootPinning k).borel}
    (h : IsSimpleRootCoordinate (rootPinning k) ((1, -1) : ℤ × ℤ) ξ a) :
    ξ = rootChar k ∧ a = rootCoord k := by
  refine eq_rootChar_and_rootCoord k h.comul_character h.character_torus h.comul_coordinate
    h.coordinate_torus fun b hb => ?_
  have h0 : (rootPinning k).rootVector ((1, -1) : ℤ × ℤ) = unitTangent 0 1 := by
    simp [rootPinning]
  exact h0 ▸ h.coordinate_rootVector b hb

/-- The negative root of `GL₂` has no coordinate. -/
theorem not_isSimpleRootCoordinate_negative (ξ a : G k ⧸ (rootPinning k).borel) :
    ¬ IsSimpleRootCoordinate (rootPinning k) ((-1, 1) : ℤ × ℤ) ξ a := fun h => by
  have hm := (mem_simpleRoots h).1
  rw [show (rootPinning k).toBorelTorus = glTwo k from rfl, positiveRoots_eq,
    Set.mem_singleton_iff] at hm
  exact absurd hm (by decide)

/-- Adding `1 - p / r` to the coordinate gives none. -/
theorem not_isSimpleRootCoordinate_translate :
    ¬ IsSimpleRootCoordinate (rootPinning k) ((1, -1) : ℤ × ℤ) (rootChar k)
      (rootCoord k + ((1 : G k ⧸ (glTwo k).borel) - rootChar k)) := fun h => by
  have h1 : Ideal.Quotient.liftₐ (glTwo k).borel
      ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)) (glTwo k).borel_le_ker_torus
      (rootCoord k + ((1 : G k ⧸ (glTwo k).borel) - rootChar k)) = 0 := h.coordinate_torus
  rw [map_add, map_sub, map_one] at h1
  rw [torus_rootCoord, torus_rootChar, zero_add, sub_eq_zero] at h1
  rw [AddMonoidAlgebra.one_def] at h1
  exact absurd ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 h1) (by decide)

end CoordinateGLTwo

section LogDifferential

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {x : C.left} {U V : C.left.Opens}
  {c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)}

/-- There is a form `dt / t` at every closed point. -/
theorem exists_logDifferential (hx : IsClosed ({x} : Set C.left)) :
    ∃ (U V : C.left.Opens) (c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)),
      IsLogDifferential x U V c :=
  let ⟨U, V, c, _, h⟩ := exists_isLogDifferential hx
  ⟨U, V, c, h⟩

/-- The residue at the point of a form on the intersection of the two opens. -/
def residue (h : IsLogDifferential x U V c) (w : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)) : k :=
  have := CurveBridge.isIntegral C.hom
  let _ := AlgebraicSet.functionFieldAlgebra C.hom
  have := CurveBridge.isCurveField C.hom
  have := h.nonempty
  CurveField.placeResidue (CurveBridge.toPlace C.hom ⟨x, h.isClosed⟩)
    (CurveBridge.omegaFibre C.hom (CurveBridge.toFibre _ _ w))

/-- The form `dt / t` has the residue one. -/
theorem residue_self (h : IsLogDifferential x U V c) : residue h c = 1 :=
  have := CurveBridge.isIntegral C.hom
  h.placeResidue_eq_one

/-- The form `w` has the class of `b c` in `H¹(C, ω)`: up to forms on the two opens, it is `b c`. -/
def IsMultiple (w c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)) (b : k) : Prop :=
  ∃ p q, sectionRes (Scheme.canonicalBundle C.hom) inf_le_left p -
    sectionRes (Scheme.canonicalBundle C.hom) inf_le_right q =
      w - (show Γ(C.left, U ⊓ V) from algebraMap k (overSections C.hom (U ⊓ V)) b) • c

omit [IsAlgClosed k] in
/-- The multiple is the value of the trace that is one at the form `c`. -/
theorem isMultiple_iff {t : Γ(Scheme.canonicalBundle C.hom, U ⊓ V) → k} (ht : IsCechTrace U V t)
    (hc : t c = 1) {w : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)} {b : k} :
    IsMultiple w c b ↔ t w = b := by
  refine (ht.eq_zero_iff _).symm.trans ?_
  rw [← sub_eq_zero (b := b)]
  refine Eq.congr_left (eq_sub_of_add_eq ?_)
  conv_rhs => rw [← sub_add_cancel w ((show Γ(C.left, U ⊓ V) from
    algebraMap k (overSections C.hom (U ⊓ V)) b) • c)]
  rw [ht.map_add, ht.map_smul, hc, mul_one]

end LogDifferential

section Class

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {P : Pinning k H X}
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup C} {α : X} {ξ a : H ⧸ P.borel}
  (κ : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom)
  {A : BunUnipotentPoint P.toBorelTorus C F}

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- There are classes at simple roots only. -/
theorem mem_simpleRoots_of_isExtensionClass {r : A.borel.algebra} (h : IsExtensionClass P κ A r) :
    α ∈ P.simpleRoots :=
  let ⟨_, _, _, _, _, _, _, _, ha, _⟩ := h
  mem_simpleRoots ha

include hG in
/-- A point has exactly one class at each simple root. -/
theorem existsUnique_class (hα : α ∈ P.simpleRoots) (A : BunUnipotentPoint P.toBorelTorus C F) :
    ∃! r, IsExtensionClass P κ A r :=
  existsUnique_isExtensionClass hG hα κ A

/-- The form `w` is the difference of two lifts of `1` to the extension of a point. -/
def IsDifference (A : BunUnipotentPoint P.toBorelTorus C F) {U V : C.left.Opens}
    (w : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)) : Prop :=
  ∃ ξ a f g, IsSimpleRootCoordinate P α ξ a ∧ IsUnitLift A ξ a U f ∧ IsUnitLift A ξ a V g ∧
    borelRes A inf_le_left f - borelRes A inf_le_right g =
      pullFixed A (U ⊓ V) (lineFunction (κ.inv.app (U ⊓ V) w))

include hG in
/-- The form `dt / t` spans `H¹(C, ω)`, and the class of an extension is the class of the form by
which two lifts of `1` differ: every form is `b dt / t` for one number `b`, up to forms on the two
opens, and this is the class of the extensions with lifts that differ by the form. -/
theorem existsUnique_class_of_form {x : C.left}
    {U V : C.left.Opens} {c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)}
    (h : IsLogDifferential x U V c) (hV : IsAffineOpen V)
    (w : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)) :
    ∃! b : k, IsMultiple w c b ∧
      ∀ A, IsDifference κ A w → IsExtensionClass P κ A (algebraMap k _ b) := by
  obtain ⟨t, ht, hc⟩ := h.exists_isCechTrace hV
  refine ⟨t w, ⟨(isMultiple_iff ht hc).2 rfl, fun A hA => ?_⟩, fun b hb =>
    ((isMultiple_iff ht hc).1 hb.1).symm⟩
  obtain ⟨ξ, a, f, g, ha, hf, hg, e⟩ := hA
  refine .of_hasClassValue hG h ht hc ha
    ⟨f, g, 1, fun _ => κ.inv.app _ w, fun _ => 1, hf, hg, ?_, ?_⟩
  · rw [Fin.sum_univ_one, map_one, one_mul]
    exact e
  · have e' : κ.hom.app _ (κ.inv.app (U ⊓ V) w) = w :=
      congrArg (fun φ : Scheme.canonicalBundle C.hom ⟶ _ => φ.app _ w) κ.inv_hom_id
    rw [Fin.sum_univ_one]
    exact (Algebra.algebraMap_eq_smul_one _).trans
      (congrArg (· • (1 : A.borel.algebra)) (congrArg t e').symm)

include hG in
/-- The class is a residue: if two lifts of `1` differ by a form, it is the residue of the form. -/
theorem isExtensionClass_residue {x : C.left} {U V : C.left.Opens}
    {c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)} (h : IsLogDifferential x U V c)
    (hV : IsAffineOpen V) {w : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)} (hw : IsDifference κ A w) :
    IsExtensionClass P κ A (algebraMap k _ (residue h w)) := by
  have := CurveBridge.isIntegral C.hom
  have := h.nonempty
  obtain ⟨t, ht, hc⟩ := h.exists_isCechTrace hV
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := existsUnique_class_of_form hG κ h hV w
  have e : residue h w = b := by
    rw [← (isMultiple_iff ht hc).1 hb, ht.eq_mul_placeResidue h, hc, one_mul]
    rfl
  exact e ▸ hb' A hw

include hG in
/-- The class is zero exactly if the extension splits, that is, has a lift of `1` over the whole
curve. -/
theorem isExtensionClass_zero_iff (ha : IsSimpleRootCoordinate P α ξ a) :
    IsExtensionClass P κ A 0 ↔ ∃ f, IsUnitLift A ξ a ⊤ f := by
  constructor
  · rintro ⟨ξ', a', x, U, V, c, f, g, ha', hc, hf, hg, e⟩
    obtain ⟨rfl, rfl⟩ := ha.unique hG ha.mem_simpleRoots ha'
    rw [map_zero, zero_mul, sub_eq_zero] at e
    have hcov : preimageOpen A ⊤ ≤ preimageOpen A U ⊔ preimageOpen A V := fun y _ =>
      hc.sup_eq_top.ge (TopologicalSpace.Opens.mem_top _ :
        (fst C ((algSpec (CommRingCat.of k)).obj (op A.borel.algebra))).left y ∈ _)
    obtain ⟨z, ⟨hz₀, hz₁⟩, -⟩ := existsUnique_overSections_glue (Z := A.borel.torsor.tot.left)
      (W := A.borel.torsor.proj.left ⁻¹ᵁ preimageOpen A ⊤)
      (W₀ := A.borel.torsor.proj.left ⁻¹ᵁ preimageOpen A U)
      (W₁ := A.borel.torsor.proj.left ⁻¹ᵁ preimageOpen A V)
      (W₀₁ := A.borel.torsor.proj.left ⁻¹ᵁ preimageOpen A (U ⊓ V))
      (fun _ hy => preimageOpen_mono A (le_top : U ≤ ⊤) hy)
      (fun _ hy => preimageOpen_mono A (le_top : V ≤ ⊤) hy) (fun _ hy => hcov hy)
      (fun _ hy => preimageOpen_mono A (inf_le_left : U ⊓ V ≤ U) hy)
      (fun _ hy => preimageOpen_mono A (inf_le_right : U ⊓ V ≤ V) hy) (fun _ hy => hy) f g e
    exact ⟨z, SchemeTorsor.IsCrossed.of_cover (preimageOpen_mono A le_top)
      (preimageOpen_mono A le_top) hcov (hz₀.symm ▸ hf) (hz₁.symm ▸ hg)⟩
  · rintro ⟨f, hf⟩
    obtain ⟨x, U, V, c, -, hc⟩ := exists_isLogDifferential_isAffineOpen C
    refine ⟨ξ, a, x, U, V, c, borelRes A le_top f, borelRes A le_top f, ha, hc,
      SchemeTorsor.IsCrossed.res (preimageOpen_mono A le_top) hf,
      SchemeTorsor.IsCrossed.res (preimageOpen_mono A le_top) hf, ?_⟩
    rw [map_zero, zero_mul]
    exact sub_eq_zero.2 ((totalRes_totalRes A le_top inf_le_left f).trans
      (totalRes_totalRes A le_top inf_le_right f).symm)

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- A map of points over `R → R'` takes the class to its image in `R'`. -/
theorem isExtensionClass_map {A' : BunUnipotentPoint P.toBorelTorus C F} (m : A ⟶ A')
    {r : A.borel.algebra} (h : IsExtensionClass P κ A r) :
    IsExtensionClass P κ A' (m.borel.map.hom r) := by
  obtain ⟨ξ, a, x, U, V, c, f, g, ha, hc, h⟩ := h
  obtain ⟨f', g', h'⟩ := HasClass.map m ⟨f, g, h⟩
  exact ⟨ξ, a, x, U, V, c, f', g', ha, hc, h'⟩

include hG in
/-- Another identification of the line with the canonical bundle multiplies the classes of all
points by the same number. -/
theorem exists_smul_isExtensionClass (hα : α ∈ P.simpleRoots)
    (κ' : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom) :
    ∃ u : kˣ, ∀ (A : BunUnipotentPoint P.toBorelTorus C F) (r : A.borel.algebra),
      IsExtensionClass P κ A r → IsExtensionClass P κ' A (u.1 • r) := by
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  obtain ⟨ξ, a, ha, -⟩ := exists_isSimpleRootCoordinate P hG hα
  obtain ⟨x, U, V, c, hV, h⟩ := exists_isLogDifferential_isAffineOpen C
  have := h.nonempty
  obtain ⟨t, ht, hc⟩ := h.exists_isCechTrace hV
  let j := κ.symm ≪≫ κ'
  have hj : ∀ (W : C.left.Opens) z, j.hom.app W (j.inv.app W z) = z := fun W z =>
    congrArg (fun φ : Scheme.canonicalBundle C.hom ⟶ _ => φ.app W z) j.inv_hom_id
  have hj' : ∀ (W : C.left.Opens) z, j.inv.app W (j.hom.app W z) = z := fun W z =>
    congrArg (fun φ : Scheme.canonicalBundle C.hom ⟶ _ => φ.app W z) j.hom_inv_id
  have ht' : IsCechTrace (C := C) U V fun z => t (j.hom.app _ z) :=
    { isAffineOpen₀ := ht.isAffineOpen₀
      isAffineOpen₁ := ht.isAffineOpen₁
      sup_eq_top := ht.sup_eq_top
      map_add := fun y z => by rw [map_add, ht.map_add]
      map_smul := fun b z => by rw [Scheme.Modules.Hom.app_smul, ht.map_smul]
      surjective := fun b => by
        obtain ⟨z, rfl⟩ := ht.surjective b
        exact ⟨j.inv.app _ z, congrArg t (hj _ z)⟩
      eq_zero_iff := fun z => by
        rw [ht.eq_zero_iff]
        constructor
        · rintro ⟨p, q, e⟩
          refine ⟨j.inv.app _ p, j.inv.app _ q, ?_⟩
          rw [← Scheme.Modules.app_sectionRes, ← Scheme.Modules.app_sectionRes, ← map_sub, e, hj']
        · rintro ⟨p, q, rfl⟩
          refine ⟨j.hom.app _ p, j.hom.app _ q, ?_⟩
          rw [← Scheme.Modules.app_sectionRes, ← Scheme.Modules.app_sectionRes, ← map_sub] }
  have hu : ∀ z, t (κ'.hom.app _ z) = t (j.hom.app _ c) * t (κ.hom.app _ z) := fun z => by
    have e : j.hom.app _ (κ.hom.app _ z) = κ'.hom.app (U ⊓ V) z :=
      congrArg (fun φ : _ ⟶ Scheme.canonicalBundle C.hom => φ.app (U ⊓ V) z)
        (κ.hom_inv_id_assoc κ'.hom)
    rw [← e, ht'.eq_mul_placeResidue h, ht.eq_mul_placeResidue h (κ.hom.app _ z), hc, one_mul]
  refine ⟨Units.mk0 _ (ht'.ne_zero h), fun A r hr => .of_hasClassValue hG h ht hc ha ?_⟩
  obtain ⟨f₀, f₁, n, d, s, h₀, h₁, e, rfl⟩ := hr.hasClassValue hG h ht hc ha
  refine ⟨f₀, f₁, n, d, s, h₀, h₁, e, ?_⟩
  simp only [hu, Finset.smul_sum, smul_smul, Units.val_mk0]

end Class

section Split

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.toBorelTorus.torusGroup C} {α : X}
  {ξ a : H ⧸ P.borel}

/-- The character of a simple root is one at the unit. -/
theorem counit_character (ha : IsSimpleRootCoordinate P α ξ a) :
    Coalgebra.counit (R := k) ξ = 1 := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective ξ
  have h : (P.torus : H →ₐ[k] AddMonoidAlgebra k X) b = AddMonoidAlgebra.single α 1 :=
    ha.character_torus
  have h1 := congrArg (Coalgebra.counit (R := k)) h
  rw [AddMonoidAlgebra.counit_single] at h1
  have h2 : Coalgebra.counit (R := k) (P.torus b) = Coalgebra.counit (R := k) b :=
    CoalgHomClass.counit_comp_apply P.torus b
  exact (h2.symm.trans h1).trans (by simp)

/-- A point whose Borel bundle has a section gives a split extension. -/
theorem exists_isUnitLift_of_section (ha : IsSimpleRootCoordinate P α ξ a)
    (A : BunUnipotentPoint P.toBorelTorus C F)
    (σ : C ⊗ (algSpec (CommRingCat.of k)).obj (op A.borel.algebra) ⟶ A.borel.torsor.tot)
    (hσ : σ ≫ A.borel.torsor.proj = 𝟙 _) : ∃ f, IsUnitLift A ξ a ⊤ f :=
  SchemeTorsor.exists_crossedFunction A.borel.torsor (U := preimageOpen A ⊤) (openι _ ≫ σ)
    (by rw [Category.assoc, hσ, Category.comp_id]) ha.comul_character (counit_character ha)
    ha.comul_coordinate

end Split

section Torus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}

/-- A point of the torus acts on `Bun_{N,F}`: it multiplies the identification of the induced torus
bundle with `F`. -/
def translate (t : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ P.torusGroup)
    (A : BunUnipotentPoint P C F) : BunUnipotentPoint P C F :=
  { A with
    toFixed := lift A.toFixed (A.borel.torsor.proj ≫ toUnit _ ≫ t) ≫ F.act
    fixed := (FurtherNotions.BorelBundle.twist ⟨⟨_, A.borel.torsor⟩, A.toFixed, A.fixed⟩
      (toUnit _ ≫ t)).induces }

/-- The point of the torus with given values of the characters. -/
def torusPoint (φ : AddMonoidAlgebra k X →ₐ[k] k) :
    𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ P.torusGroup :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) <| by
    refine (Spec.map_comp _ _).symm.trans ?_
    exact (congrArg Spec.map (CommRingCat.hom_ext φ.comp_algebraMap)).trans (Spec.map_id _)

/-- A point of the torus divides the inverse image of a section of the line of a character by its
value. -/
theorem pullFixed_translate (φ : AddMonoidAlgebra k X →ₐ[k] k) (A : BunUnipotentPoint P C F)
    {α : X} {U : C.left.Opens} (s : Γ(F.associatedBundle (FDComod.character k α), U)) :
    φ (AddMonoidAlgebra.single α 1) • pullFixed (translate (torusPoint φ) A) U (lineFunction s) =
      pullFixed A U (lineFunction s) := by
  let E := A.borel.torsor
  let h := A.toFixed
  let g : E.tot ⟶ P.torusGroup := E.proj ≫ toUnit _ ≫ torusPoint φ
  have hF := (SplitTorus.mem_equivariantSections_lineVector_iff F U α (lineFunction s)).1
    (tmul_lineFunction s ▸ (show equivariantSections C.hom F.proj.left F.schemeAct
      F.schemeAct_proj (FDComod.character k α) U from s).2)
  let Q : E.tot ⟶ SplitTorus.productOver F :=
    Over.homMk (pullback.lift h.left g.left (by
        rw [Over.w F.proj, Over.w h]
        exact (Over.w g).symm)) (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ F.proj.left ≫ C.hom = _
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      rw [Over.w F.proj]
      exact Over.w h)
  have hQ₁ : Q ≫ SplitTorus.productProj F = h := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hQ₂ : Q ≫ SplitTorus.productGroup F = g := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have hQ : Q ≫ SplitTorus.productAct F = (translate (torusPoint φ) A).toFixed := by
    rw [SplitTorus.productAct_eq, comp_lift_assoc, hQ₁, hQ₂]
    rfl
  have hle : E.proj.left ⁻¹ᵁ preimageOpen A U ≤ h.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Over.comp_left,
      ← Over.comp_left, A.fixed.comp_proj]
  let T := overMap (W := pullback.fst (F.proj.left ≫ C.hom) _ ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U))
    (W' := E.proj.left ⁻¹ᵁ preimageOpen A U) Q.left ((Over.w Q).trans (Over.w E.proj).symm) (by
      rw [← Scheme.Hom.comp_preimage Q.left, show Q.left ≫ pullback.fst _ _ =
        h.left from congrArg CommaMorphism.left hQ₁]
      exact hle)
  have hP : T (projMap (H := AddMonoidAlgebra k X) C.hom F.proj.left U (lineFunction s)) =
      pullFixed A U (lineFunction s) :=
    (overMap_comp _ _ _ _ _ _ _).trans (overMap_congr (congrArg CommaMorphism.left hQ₁) _
      (by rw [Over.w F.proj, Over.w h]; exact (Over.w E.proj).symm) _ hle _)
  have hA : T (actMap C.hom F.proj.left F.schemeAct F.schemeAct_proj U (lineFunction s)) =
      pullFixed (translate (torusPoint φ) A) U (lineFunction s) :=
    (overMap_comp _ _ _ _ _ _ _).trans (overMap_congr (congrArg CommaMorphism.left hQ) _
      (by rw [Over.w F.proj]
          exact (Over.w (translate (torusPoint φ) A).toFixed).trans (Over.w E.proj).symm) _ _ _)
  have hG : T (groupMap C.hom F.proj.left U (AddMonoidAlgebra.single α 1)) =
      algebraMap k _ (φ (AddMonoidAlgebra.single α 1)) := by
    have e : Q.left ≫ pullback.snd (F.proj.left ≫ C.hom)
        (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k X)))) =
        (E.proj ≫ toUnit _).left ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) :=
      congrArg CommaMorphism.left (hQ₂.trans (Category.assoc _ _ _).symm)
    have e₁ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k X))) =
        Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext φ.comp_algebraMap)
    have e₂ : (E.proj ≫ toUnit _).left ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) =
        E.proj.left ≫ (C ⊗ (algSpec (CommRingCat.of k)).obj (op A.borel.algebra)).hom := by
      rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 _ from rfl, Spec.map_id]
      exact (Over.w (E.proj ≫ toUnit _)).trans (Over.w E.proj).symm
    refine (overMap_comp _ pullback.condition.symm Q.left _ le_top _
      (toSpecSections (AddMonoidAlgebra k X) (AddMonoidAlgebra.single α 1))).trans ?_
    refine (overMap_congr e _ (by rw [Category.assoc, e₁, e₂]) _ le_top _).trans ?_
    refine (overMap_comp _ e₁ _ e₂ le_rfl le_top
      (toSpecSections (AddMonoidAlgebra k X) (AddMonoidAlgebra.single α 1))).symm.trans ?_
    refine (congrArg _ (toSpecSections_map φ e₁ _)).trans ?_
    exact AlgHom.commutes ((overMap (E.proj ≫ toUnit _).left e₂ le_top).comp (toSpecSections k)) _
  refine (Algebra.smul_def _ _).trans ((congrArg₂ (· * ·) hG.symm hA.symm).trans ?_)
  exact (mul_comm _ _).trans ((map_mul T _ _).symm.trans ((congrArg T hF.symm).trans hP))

end Torus

section Harmless

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {P : Pinning k H X}
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup C} {α : X}
  (κ : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom)

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- A point of the torus multiplies the class at a simple root by the value of the root. -/
theorem isExtensionClass_translate (φ : AddMonoidAlgebra k X →ₐ[k] k)
    {A : BunUnipotentPoint P.toBorelTorus C F} {r : A.borel.algebra}
    (h : IsExtensionClass P κ A r) :
    IsExtensionClass P κ (translate (torusPoint φ) A) (φ (AddMonoidAlgebra.single α 1) • r) := by
  obtain ⟨ξ, a, x, U, V, c, f, g, ha, hc, hf, hg, e⟩ := h
  have hb : ∀ (b : k) (p q : borelFunctions A (U ⊓ V)), p * b • q = b • p * q := fun b p q => by
    rw [mul_smul_comm, smul_mul_assoc]
  let q : borelFunctions A (U ⊓ V) :=
    pullFixed (translate (torusPoint φ) A) (U ⊓ V) (lineFunction (κ.inv.app (U ⊓ V) c))
  refine ⟨ξ, a, x, U, V, c, f, g, ha, hc, hf, hg, e.trans ?_⟩
  rw [← pullFixed_translate φ A]
  exact (hb _ _ q).trans (congrArg (· * q) (map_smul (scalarFunctions A (U ⊓ V)) _ r).symm)

include hG in
/-- The simple roots have any given values at a point of the torus. -/
theorem exists_values (u : P.simpleRoots → kˣ) :
    ∃ φ : AddMonoidAlgebra k X →ₐ[k] k, ∀ α, φ (AddMonoidAlgebra.single α.1 1) = (u α).1 := by
  obtain ⟨θ, hθ⟩ := SatakeTheory.HeckeSlices.exists_powerSeries_character hG P.toBorelTorus
    (fun α => PowerSeries.C (u α).1) fun α => (u α).isUnit.map PowerSeries.C
  exact ⟨AddMonoidAlgebra.lift k k X
    ((PowerSeries.constantCoeff (R := k)).toMonoidHom.comp θ), fun α => by simp [hθ α]⟩

/-- The sum of the classes for the isomorphisms that an identification of `F` with `ρ(ω)` gives. -/
def IsCharacterOf {θ : SatakeTheory.CanonicalSquareRoot C.hom}
    (i : RhoIdentification P.toBorelTorus θ F)
    (χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory) : Prop :=
  ∃ κ : ∀ α : P.simpleRoots,
      F.associatedBundle (FDComod.character k α.1) ≅ Scheme.canonicalBundle C.hom,
    (∀ α, i.IsRootIso (κ α)) ∧ ∀ A, ∃ r : P.simpleRoots → A.borel.algebra,
      (∀ α, IsExtensionClass P (κ α) A (r α)) ∧ lineValue χ A = ∑ᶠ α, r α

variable {χ χ' : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
  (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The character is the sum of the classes for the fixed identification. -/
theorem isExtensionCharacter_iff : IsExtensionCharacter P F χ ↔
    ∃ _ : Nonempty (Σ θ, RhoIdentification P.toBorelTorus θ F),
      IsCharacterOf (rhoIdentification P.toBorelTorus F) χ :=
  Iff.rfl

include hG in
/-- Every identification has a character, the sum of its classes. -/
theorem exists_isCharacterOf {θ : SatakeTheory.CanonicalSquareRoot C.hom}
    (i : RhoIdentification P.toBorelTorus θ F) : ∃ χ, IsCharacterOf i χ := by
  choose κ hκ _ using fun α : P.simpleRoots => i.existsUnique_isRootIso hG α.2
  obtain ⟨χ, h⟩ := exists_lineValue_eq_classes hG κ
  exact ⟨χ, κ, hκ, h⟩

include hG in
/-- A torus bundle has at most one character. -/
theorem lineValue_eq (h : IsExtensionCharacter P F χ) (h' : IsExtensionCharacter P F χ')
    (A : BunUnipotentPoint P.toBorelTorus C F) : lineValue χ A = lineValue χ' A := by
  obtain ⟨_, κ, hi, hκ⟩ := h
  obtain ⟨_, κ', hi', hκ'⟩ := h'
  obtain rfl : κ = κ' := funext fun α =>
    ((rhoIdentification P.toBorelTorus F).existsUnique_isRootIso hG α.2).unique (hi α) (hi' α)
  obtain ⟨r, hr, e⟩ := hκ A
  obtain ⟨r', hr', e'⟩ := hκ' A
  exact e.trans ((finsum_congr fun α =>
    (existsUnique_isExtensionClass hG α.2 (κ α) A).unique (hr α) (hr' α)).trans e'.symm)

include hG in
/-- The choice of the square root and of the identification is harmless: the characters for two
identifications, also with different square roots, are carried to each other by a point of the
torus. -/
theorem exists_torusPoint {θ η : SatakeTheory.CanonicalSquareRoot C.hom}
    {i : RhoIdentification P.toBorelTorus θ F} {j : RhoIdentification P.toBorelTorus η F}
    (h : IsCharacterOf i χ) (h' : IsCharacterOf j χ') :
    ∃ t, ∀ A, lineValue χ' A = lineValue χ (translate t A) := by
  obtain ⟨κ, -, hκ⟩ := h
  obtain ⟨κ', -, hκ'⟩ := h'
  choose u hu using fun α : P.simpleRoots => exists_smul_isExtensionClass hG (κ α) α.2 (κ' α)
  obtain ⟨φ, hφ⟩ := exists_values hG u
  refine ⟨torusPoint φ, fun A => ?_⟩
  obtain ⟨r, hr, e⟩ := hκ A
  obtain ⟨r', hr', e'⟩ := hκ' A
  obtain ⟨s, hs, e''⟩ := hκ (translate (torusPoint φ) A)
  refine e'.trans (Eq.trans (finsum_congr fun α => ?_) e''.symm)
  refine ((existsUnique_isExtensionClass hG α.2 (κ' α) A).unique (hr' α) (hu α A _ (hr α))).trans ?_
  rw [← hφ α]
  exact (existsUnique_isExtensionClass hG α.2 (κ α) (translate (torusPoint φ) A)).unique
    (isExtensionClass_translate (κ α) φ (hr α)) (hs α)

include hG in
/-- A point of the torus carries a character to its negative. -/
theorem exists_torusPoint_neg (h : IsExtensionCharacter P F χ) :
    ∃ t, ∀ A, lineValue χ (translate t A) = -lineValue χ A := by
  obtain ⟨-, κ, -, hκ⟩ := h
  obtain ⟨φ, hφ⟩ := exists_values hG fun _ : P.simpleRoots => -1
  refine ⟨torusPoint φ, fun A => ?_⟩
  obtain ⟨r, hr, e⟩ := hκ A
  obtain ⟨s, hs, e'⟩ := hκ (translate (torusPoint φ) A)
  refine e'.trans (Eq.trans (finsum_congr fun α => ?_)
    ((finsum_neg_distrib r).trans (congrArg (-·) e.symm)))
  refine ((existsUnique_isExtensionClass hG α.2 (κ α) (translate (torusPoint φ) A)).unique (hs α)
    (isExtensionClass_translate (κ α) φ (hr α))).trans ?_
  rw [hφ α, Units.val_neg, Units.val_one]
  exact neg_one_smul k (r α)

include hG in
/-- The character is additive: for any isomorphisms of the lines of the simple roots with `ω` it is
a linear function of the classes. -/
theorem exists_linearMap (h : IsExtensionCharacter P F χ) (κ : ∀ α : P.simpleRoots,
      F.associatedBundle (FDComod.character k α.1) ≅ Scheme.canonicalBundle C.hom) :
    ∃ φ : (P.simpleRoots → k) →ₗ[k] k, ∀ (A : BunUnipotentPoint P.toBorelTorus C F) s,
      (∀ α, IsExtensionClass P (κ α) A (algebraMap k _ (s α))) →
        lineValue χ A = algebraMap k A.borel.algebra (φ s) := by
  have := (P.finite_positiveRoots.subset P.simpleRoots_subset).to_subtype
  have := Fintype.ofFinite P.simpleRoots
  obtain ⟨_, κ', -, h⟩ := h
  choose u hu using fun α : P.simpleRoots => exists_smul_isExtensionClass hG (κ α) α.2 (κ' α)
  refine ⟨∑ α, (u α).1 • LinearMap.proj α, fun A s hs => ?_⟩
  obtain ⟨r, hr, e⟩ := h A
  have hr' : ∀ α, r α = algebraMap k _ ((u α).1 * s α) := fun α =>
    (existsUnique_isExtensionClass hG α.2 (κ' α) A).unique (hr α) (by
      rw [map_mul, ← Algebra.smul_def]
      exact hu α A _ (hs α))
  refine e.trans ((finsum_eq_sum_of_fintype r).trans ?_)
  simp [hr']

end Harmless

section Independent

open PositiveGradedBialgebra BunUnipotent BunUnipotent.Cospan FurtherNotions.BunUnipotent SplitTorus
  CurveBridge

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {H : Type} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {P : Pinning k H X}

include hG in
/-- The coordinates of the simple roots take any values at points of the unipotent radical. -/
theorem exists_radicalPoint {ξ a : P.simpleRoots → H ⧸ P.borel}
    (h : ∀ α, IsSimpleRootCoordinate P α.1 (ξ α) (a α)) {R : Type} [CommRing R] [Algebra k R]
    (c : P.simpleRoots → R) : ∃ g : Points k (H ⧸ P.radical) R,
      ∀ α, pointHom g (P.toBorelTorus.radicalRestriction (a α)) = c α := by
  classical
  obtain ⟨deg, hA, hdeg, hsimple⟩ := P.toBorelTorus.exists_isPositiveGrading_height hG
  obtain ⟨I, ⟨G⟩⟩ := exists_generators (k := k)
    (CharacterAction.conjugation P.isNormalised_radical).grading
  have := G.finite hA
  have hbij := P.toBorelTorus.bijOn_degree hG hA G
  have hinj : Function.Injective G.degree := fun x y h => hbij.injOn trivial trivial h
  have key (β : P.simpleRoots) : ∃ (j : I) (t : k), G.degree j = β.1 ∧
      t • G.elem j = P.toBorelTorus.radicalRestriction (a β) ∧ t ≠ 0 := by
    obtain ⟨j, -, hj⟩ := hbij.surjOn β.2.1
    have hi := (hsimple _ β.2.1).2 β.2
    rw [← hj] at hi
    obtain ⟨t, ht⟩ := G.exists_smul_elem_eq hA hinj (by rw [hi]; norm_num)
      (fun i => hi ▸ (by
        have := hdeg _ (hbij.mapsTo (Set.mem_univ i))
        omega)) (hj ▸ (h β).radicalRestriction_mem_grading)
    refine ⟨j, t, hj, ht, fun h0 => ?_⟩
    obtain ⟨v, hv⟩ := (h β).exists_toForm_eq_one hG β.2
    rw [← ht, h0, zero_smul, map_zero] at hv
    exact zero_ne_one hv
  choose j t hj ht ht₀ using key
  have hj' : Function.Injective j := fun α β e => Subtype.ext (by rw [← hj, ← hj, e])
  refine ⟨(G.pointsEquiv hA).symm (Function.extend j (fun α => (t α)⁻¹ • c α) 0), fun α => ?_⟩
  rw [← ht α, map_smul]
  refine (congrArg (t α • ·) ((congrFun (G.coord_pointsEquiv_symm hA _) (j α)).trans
    (hj'.extend_apply _ _ α))).trans ?_
  rw [smul_smul, mul_inv_cancel₀ (ht₀ α), one_smul]

variable {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup C}

include hG in
/-- Every family of numbers is the family of the classes of a point at the simple roots. -/
theorem exists_classes (κ : ∀ α : P.simpleRoots,
      F.associatedBundle (FDComod.character k α.1) ≅ Scheme.canonicalBundle C.hom)
    (s : P.simpleRoots → k) : ∃ A : BunUnipotentPoint P.toBorelTorus C F,
      A.borel.algebra = CommAlgCat.of k k ∧
        ∀ α, IsExtensionClass P (κ α) A (algebraMap k _ (s α)) := by
  classical
  have : AlgebraicGeometry.IsIntegral C.left := CurveBridge.isIntegral C.hom
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r₀, hr₀⟩ := P.toBorelTorus.exists_torusRetraction hinj hA
  choose ξ a ha r hr hξ using fun α : P.simpleRoots => exists_isSimpleRootCoordinate P hG α.2
  obtain ⟨x, U, V, c, hV, h⟩ := exists_isLogDifferential_isAffineOpen C
  obtain ⟨t, ht, hc⟩ := h.exists_isCechTrace hV
  obtain ⟨U₀, U₁, h₀, h₁, hcov, h₀₁, _, e, he₀, he₁⟩ := exists_curveTwoCharts F
  obtain ⟨t', ht', hl⟩ := ht.exists_forall_eq h₀ h₁ hcov
  obtain ⟨c', hc'⟩ := ht'.surjective 1
  let z (α : P.simpleRoots) := (κ α).inv.app (U₀ ⊓ U₁) c'
  let γ (α : P.simpleRoots) := overlapValue h₀ h₀₁ e he₀ (z α)
  obtain ⟨g, hg⟩ := exists_radicalPoint hG ha
    (R := (chartFunctor (chartAlg C.hom (U₀ ⊓ U₁))).obj (CommAlgCat.of k k))
    fun α => chartLeft _ (CommAlgCat.of k k) (-(s α • γ α))
  obtain ⟨T, v, hv, E, w, hw, hy⟩ :=
    exists_point_hasTransition e hA hinj hr₀ (CommAlgCat.of k k) g
  refine ⟨⟨⟨CommAlgCat.of k k, T⟩, v, hv, E, w, hw⟩, rfl, fun α => ?_⟩
  obtain ⟨s', hs', -⟩ := existsUnique_isExtensionClass hG α.2 (κ α)
    ⟨⟨CommAlgCat.of k k, T⟩, v, hv, E, w, hw⟩
  have hcl : HasClass (ξ α) (a α) U₀ U₁ (z α) _ s' := by
    have h1 := hs'.hasClassValue hG h ht hc (ha α)
    rw [hξ α] at h1 ⊢
    exact (h1.of_haveSameClass hinj (hr α) h.sup_eq_top h₀ h₁ hcov
      fun d d' hd => hl _ _ (hd.map (κ α).hom)).hasClass_inv hinj (hr α) ht' hc'
  obtain ⟨b₀, b₁, hb⟩ := exists_eq_transition h₀ h₁ h₀₁ e he₀ he₁ hy (ha α).comul_character
    (ha α).character_torus (ha α).comul_coordinate (ha α).coordinate_torus
    ((congrArg (pointHom g) ((ha α).radicalRestriction_character hA)).trans (map_one _)) hcl
  have hrid : ∀ (b : k) (f : chartAlg C.hom (U₀ ⊓ U₁)), Algebra.TensorProduct.rid k k _
      (chartRight (chartAlg C.hom (U₀ ⊓ U₁)) (CommAlgCat.of k k) b *
        chartLeft (chartAlg C.hom (U₀ ⊓ U₁)) (CommAlgCat.of k k) f) = b • f := fun b f => by
    refine (congrArg _ (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _)).trans ?_
    rw [one_mul, mul_one]
    exact Algebra.TensorProduct.rid_tmul _ _ _
  have hmem : -(s α • γ α) + s' • γ α ∈ LinearMap.range
      (lineDifference (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right)
        (e.point (Multiplicative.ofAdd α.1))) :=
    ⟨_, (rid_chartMap_sub _ _ _ b₀ b₁).symm.trans ((congrArg _ hb).trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) ((congrArg _ (hg α)).trans ((Algebra.TensorProduct.rid_tmul _ _ _).trans
        (one_smul k _))) (hrid s' (γ α)))))⟩
  have hγ : γ α ∉ LinearMap.range (lineDifference (chartAlgRes C.hom inf_le_left)
      (chartAlgRes C.hom inf_le_right) (e.point (Multiplicative.ofAdd α.1))) :=
    overlapValue_notMem_range h₀ h₁ h₀₁ e he₀ he₁ fun p q hpq => by
      have h0 : t' c' = 0 := (ht'.eq_zero_iff _).2 ⟨(κ α).hom.app _ p, (κ α).hom.app _ q, by
        rw [← Scheme.Modules.app_sectionRes, ← Scheme.Modules.app_sectionRes, ← map_sub, hpq]
        exact congrArg (fun φ : Scheme.canonicalBundle C.hom ⟶ _ => φ.app _ c') (κ α).inv_hom_id⟩
      exact one_ne_zero (hc'.symm.trans h0)
  have hs : s' = s α := (neg_smul_sub_mem_iff hγ hmem).1 (by
    rw [sub_self]
    exact zero_mem _)
  exact hs ▸ hs'

variable {χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
  (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}

include hG in
/-- A character depends on every simple root: it takes all values on the points whose extensions at
the other simple roots split. -/
theorem exists_lineValue_eq (h : IsExtensionCharacter P F χ) (α : P.simpleRoots) (s : k) :
    ∃ A : BunUnipotentPoint P.toBorelTorus C F, A.borel.algebra = CommAlgCat.of k k ∧
      lineValue χ A = algebraMap k A.borel.algebra s ∧ ∀ β : P.simpleRoots, β ≠ α → ∀ κ :
        F.associatedBundle (FDComod.character k β.1) ≅ Scheme.canonicalBundle C.hom,
          IsExtensionClass P κ A 0 := by
  classical
  obtain ⟨_, κ, -, hκ⟩ := h
  obtain ⟨A, hA, hs⟩ := exists_classes hG κ (Pi.single α s)
  obtain ⟨r, hr, e⟩ := hκ A
  have hr' : ∀ β, r β = algebraMap k _ (Pi.single (M := fun _ => k) α s β) := fun β =>
    (existsUnique_class hG (κ β) β.2 A).unique (hr β) (hs β)
  refine ⟨A, hA, e.trans ((finsum_eq_single r α fun β hβ => ?_).trans ?_), fun β hβ κ' => ?_⟩
  · rw [hr', Pi.single_eq_of_ne hβ, map_zero]
  · rw [hr', Pi.single_eq_same]
  · obtain ⟨u, hu⟩ := exists_smul_isExtensionClass hG (κ β) β.2 κ'
    have h0 := hs β
    rw [Pi.single_eq_of_ne hβ, map_zero] at h0
    exact smul_zero (A := A.borel.algebra) u.1 ▸ hu A 0 h0

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CharZero k] in
/-- The class for the negative of an isomorphism is the negative. -/
theorem isExtensionClass_neg {α : X}
    {κ κ' : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom}
    (hκ : κ'.inv = -κ.inv) {A : BunUnipotentPoint P.toBorelTorus C F} {r : A.borel.algebra}
    (h : IsExtensionClass P κ A r) : IsExtensionClass P κ' A (-r) := by
  obtain ⟨ξ, a, x, U, V, c, f, g, h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨ξ, a, x, U, V, c, f, g, h₁, h₂, h₃, h₄, h₅.trans ?_⟩
  have e : lineFunction (κ'.inv.app (U ⊓ V) c) = -lineFunction (κ.inv.app (U ⊓ V) c) := by
    rw [hκ]
    exact map_neg (TensorProduct.rid k _) _
  rw [e, map_neg, map_neg, neg_mul_neg]

include hG in
/-- The identification with `ρ(ω)` fixes the sign: the negative of a character is none. -/
theorem exists_neg_not_isExtensionCharacter (h : IsExtensionCharacter P F χ) (α : P.simpleRoots) :
    ∃ χ' : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
        (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory,
      (∀ A, lineValue χ' A = -lineValue χ A) ∧ ¬ IsExtensionCharacter P F χ' := by
  obtain ⟨-, κ, -, hκ⟩ := id h
  obtain ⟨χ', hχ'⟩ := exists_lineValue_eq_classes hG fun α =>
    (⟨-(κ α).hom, -(κ α).inv, by simp, by simp⟩ :
      F.associatedBundle (FDComod.character k α.1) ≅ Scheme.canonicalBundle C.hom)
  have hn (A) : lineValue χ' A = -lineValue χ A := by
    obtain ⟨r, hr, e⟩ := hκ A
    obtain ⟨r', hr', e'⟩ := hχ' A
    refine e'.trans (Eq.trans (finsum_congr fun α => ?_)
      ((finsum_neg_distrib r).trans (congrArg (-·) e.symm)))
    exact (existsUnique_isExtensionClass hG α.2 _ A).unique (hr' α)
      (isExtensionClass_neg rfl (hr α))
  refine ⟨χ', hn, fun h' => ?_⟩
  obtain ⟨A, hA, e, -⟩ := exists_lineValue_eq hG h α 1
  have : Nontrivial A.borel.algebra := hA ▸ (inferInstance : Nontrivial k)
  have := (lineValue_eq hG h h' A).trans (hn A)
  rw [e] at this
  have h2 : algebraMap k A.borel.algebra 2 = 0 := by
    rw [map_ofNat, ← one_add_one_eq_two]
    rw [map_one] at this
    exact add_eq_zero_iff_eq_neg.2 this
  exact two_ne_zero ((algebraMap k A.borel.algebra).injective (h2.trans (map_zero _).symm))

end Independent

section GLTwo

open GLTwoBorelTorus DerivedGeometry

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {F : SchemeTorsor (rootPinning k).toBorelTorus.torusGroup C}

/-- For `GL₂` the points over `k` are classified by their classes: each number is the class of one
point, up to isomorphism. -/
theorem exists_iso_iff_isExtensionClass
    (κ : F.associatedBundle (FDComod.character k ((1, -1) : ℤ × ℤ)) ≅ Scheme.canonicalBundle C.hom)
    (s : k) : ∃ A : BunUnipotentPoint (rootPinning k).toBorelTorus C F,
      A.borel.algebra = CommAlgCat.of k k ∧
        ∀ A' : BunUnipotentPoint (rootPinning k).toBorelTorus C F,
          A'.borel.algebra = CommAlgCat.of k k →
            (Nonempty (A ≅ A') ↔ IsExtensionClass (rootPinning k) κ A' (algebraMap k _ s)) := by
  have hG := LanglandsSatake.isReductive_glTwo k
  have := LanglandsSatake.connectedSpace_glTwo k
  have hα : ((1, -1) : ℤ × ℤ) ∈ (rootPinning k).simpleRoots := simple_iff.2 rfl
  have hroot : ∀ α : (rootPinning k).simpleRoots, α = ⟨(1, -1), hα⟩ := fun α =>
    Subtype.ext (simple_iff.1 α.2)
  let κ₀ : ∀ α : (rootPinning k).simpleRoots,
      F.associatedBundle (FDComod.character k α.1) ≅ Scheme.canonicalBundle C.hom := fun α =>
    eqToIso (congrArg (fun α => F.associatedBundle (FDComod.character k α)) (simple_iff.1 α.2)) ≪≫ κ
  obtain ⟨χ, hκ₀⟩ := exists_lineValue_eq_classes hG κ₀
  obtain ⟨u, hu⟩ := exists_smul_isExtensionClass hG (κ₀ ⟨_, hα⟩) hα κ
  obtain ⟨A, hA, h⟩ := FurtherNotions.BunUnipotent.exists_iso_iff_lineValue ⟨κ₀, hκ₀⟩ (u.1⁻¹ * s)
  refine ⟨A, hA, fun A' hA' => (h A' hA').trans ?_⟩
  obtain ⟨r, hr, hsum⟩ := hκ₀ A'
  rw [hsum, finsum_eq_single _ ⟨_, hα⟩ fun α hne => (hne (hroot α)).elim]
  have hr' := hu A' _ (hr ⟨_, hα⟩)
  constructor
  · intro e
    rw [e, Algebra.smul_def, ← map_mul, mul_inv_cancel_left₀ u.ne_zero] at hr'
    exact hr'
  · intro e
    rw [map_mul, (existsUnique_isExtensionClass hG hα κ A').unique e hr', Algebra.smul_def,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ u.ne_zero, map_one, one_mul]

/-- For `GL₂` no constant is the character of a curve. -/
theorem not_isExtensionCharacter_constantMap (c : k) :
    ¬ IsExtensionCharacter (rootPinning k) F (ClassicalPrestack.constantMap _ c) := fun h => by
  obtain ⟨A, hA, h⟩ := FurtherNotions.BunUnipotent.exists_iso_iff_lineValue h.isRootCharacter (c + 1)
  have h1 : algebraMap k A.borel.algebra c = algebraMap k A.borel.algebra (c + 1) :=
    (h A hA).1 ⟨Iso.refl A⟩
  have : Nontrivial A.borel.algebra := hA ▸ (inferInstance : Nontrivial k)
  exact one_ne_zero (left_eq_add.1 ((algebraMap k A.borel.algebra).injective h1))

end GLTwo

section Character

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup C}

/-- For `F = ρ(ω)` there is a character. -/
theorem exists_character [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) {θ : C.left.Modules}
    (hθ : Nonempty (tensorObj θ θ ≅ Scheme.canonicalBundle C.hom))
    (hF : IsRhoTorsor P.toBorelTorus θ F) : ∃ χ, IsExtensionCharacter P F χ :=
  exists_isExtensionCharacter hG P θ hθ F hF

/-- Without simple roots the character is zero. -/
theorem isExtensionCharacter_iff_of_isEmpty [CharZero k] [IsEmpty P.simpleRoots]
    [h : Nonempty (Σ θ, RhoIdentification P.toBorelTorus θ F)]
    (χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory) :
    IsExtensionCharacter P F χ ↔ ∀ A, lineValue χ A = 0 := by
  constructor
  · rintro ⟨_, κ, -, h⟩ A
    obtain ⟨r, -, hr⟩ := h A
    exact hr.trans (finsum_of_isEmpty _)
  · exact fun h' => ⟨h, fun α => isEmptyElim α, fun α => isEmptyElim α, fun A =>
      ⟨fun α => isEmptyElim α, fun α => isEmptyElim α, (h' A).trans (finsum_of_isEmpty _).symm⟩⟩

end Character

section GroupWithoutRoots

open MultiplicativeGroup DerivedGeometry

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {F : SchemeTorsor (pinning k).toBorelTorus.torusGroup C}

/-- For the multiplicative group the only constant that is a character is zero. -/
theorem isExtensionCharacter_constantMap_iff
    [Nonempty (Σ θ, RhoIdentification (pinning k).toBorelTorus θ F)] (c : k) :
    IsExtensionCharacter (pinning k) F (ClassicalPrestack.constantMap _ c) ↔ c = 0 := by
  have : IsEmpty (pinning k).simpleRoots := Set.isEmpty_coe_sort.2 (simpleRoots_eq_empty k)
  rw [isExtensionCharacter_iff_of_isEmpty]
  constructor
  · intro h
    obtain ⟨A, hA⟩ := exists_point_of_injective (F := F) (P := (pinning k).toBorelTorus)
      (fun _ _ h => h) (CommAlgCat.of k k)
    have : Nontrivial A.borel.algebra := hA ▸ (inferInstance : Nontrivial k)
    exact (map_eq_zero (algebraMap k A.borel.algebra)).1 (h A)
  · rintro rfl A
    exact map_zero (algebraMap k _)

end GroupWithoutRoots

section ProjectiveLine

open GLTwoBorelTorus DerivedGeometry

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- On the projective line `GL₂` has a torus bundle `ρ(ω)`, with a character. -/
theorem exists_character_projectiveLine :
    ∃ (F : SchemeTorsor (rootPinning k).toBorelTorus.torusGroup (projectiveLine k))
      (χ : (bunUnipotentStack (rootPinning k).toBorelTorus (projectiveLine k) F).toBasedCategory ⥤ᵇ
        (ClassicalPrestack.affineLine k).toBasedCategory),
      IsExtensionCharacter (rootPinning k) F χ := by
  have := LanglandsSatake.connectedSpace_glTwo k
  obtain ⟨θ, hθ, e⟩ := exists_root_canonicalBundle_line k
  obtain ⟨F, hF⟩ := exists_isRhoTorsor (rootPinning k).toBorelTorus
    (StatementNotions.isLocallyFreeOfRank_one hθ)
  exact ⟨F, exists_character (LanglandsSatake.isReductive_glTwo k) e hF⟩

/-- On the projective line `GL₂` has a character whose negative is none. -/
theorem exists_character_neg_projectiveLine :
    ∃ (F : SchemeTorsor (rootPinning k).toBorelTorus.torusGroup (projectiveLine k))
      (χ χ' : (bunUnipotentStack (rootPinning k).toBorelTorus
        (projectiveLine k) F).toBasedCategory ⥤ᵇ (ClassicalPrestack.affineLine k).toBasedCategory),
      IsExtensionCharacter (rootPinning k) F χ ∧ (∀ A, lineValue χ' A = -lineValue χ A) ∧
        ¬ IsExtensionCharacter (rootPinning k) F χ' := by
  have := LanglandsSatake.connectedSpace_glTwo k
  obtain ⟨F, χ, h⟩ := exists_character_projectiveLine (k := k)
  obtain ⟨χ', h'⟩ := exists_neg_not_isExtensionCharacter (LanglandsSatake.isReductive_glTwo k) h
    ⟨((1, -1) : ℤ × ℤ), simple_iff.2 rfl⟩
  exact ⟨F, χ, χ', h, h'⟩

/-- On the projective line a torus bundle of `GL₂` whose root has the trivial line has no
character. -/
theorem not_isExtensionCharacter_of_iso
    {F : SchemeTorsor (rootPinning k).toBorelTorus.torusGroup (projectiveLine k)}
    (e : F.associatedBundle (FDComod.character k ((1, -1) : ℤ × ℤ)) ≅
      structureModule (projectiveLine k).left)
    (χ : (bunUnipotentStack (rootPinning k).toBorelTorus (projectiveLine k) F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory) :
    ¬ IsExtensionCharacter (rootPinning k) F χ := fun ⟨_, κ, _⟩ =>
  (isEmpty_canonicalBundle_line_iso k).false
    ((κ ⟨(1, -1), simple_iff.2 rfl⟩).symm ≪≫ e)

end ProjectiveLine

end LanglandsStatement.ExtensionCharacterSanity

end
