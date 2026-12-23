import Canon.AlgebraicGeometry.Group.Isogeny
import Canon.Lemmas.GroupScheme.ConstantGroup
import Canon.Lemmas.GroupScheme.FppfLift
import Canon.Lemmas.GroupScheme.KernelFinite
import Canon.Lemmas.GroupScheme.MultiplicativeGroupField
import Canon.Lemmas.GroupScheme.RootsOfUnityCharP
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for isogenies, central isogenies and trivial central covers
-/

namespace AlgebraicGeometry.GroupScheme.IsogenySanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

section General

variable {K : Type u} [Field K] {G H : Grp (Over (Spec (CommRingCat.of K)))}

/-- A homomorphism of group schemes whose morphism of schemes is flat, surjective and locally of
finite presentation, and whose kernel is finite, is an isogeny: a point of `H` lifts to `G` over
the base change of `f` itself. -/
theorem isIsogeny_of_fppf (f : G ⟶ H) [Flat f.hom.hom.left] [Surjective f.hom.hom.left]
    [LocallyOfFinitePresentation f.hom.hom.left] (hker : IsFinite (Grp.kernel f).X.hom) :
    IsIsogeny f :=
  ⟨exists_fppf_lift f.hom.hom, hker⟩

/-- An isogeny is surjective on the underlying spaces. -/
theorem surjective_left_of_isIsogeny (f : G ⟶ H) (hf : IsIsogeny f) :
    Surjective f.hom.hom.left :=
  surjective_left_of_exists_lift f.hom.hom fun T c =>
    let ⟨T', g, b, _, hg, _, hgb⟩ := hf.1 T c
    ⟨T', g, b, hg, hgb⟩

/-- The kernel condition is the finiteness of the fibre of `f` over the unit section of `H`, a
fibre product of schemes: the group scheme `ker f` has this fibre as its scheme, whatever fibre
product is chosen for it. -/
theorem isIsogeny_iff_fibre (f : G ⟶ H) :
    IsIsogeny f ↔
      (∀ (T : Over (Spec (CommRingCat.of K))) (c : T ⟶ H.X),
        ∃ (T' : Over (Spec (CommRingCat.of K))) (g : T' ⟶ T) (b : T' ⟶ G.X),
          Flat g.left ∧ Surjective g.left ∧ LocallyOfFinitePresentation g.left ∧
            g ≫ c = b ≫ f.hom.hom) ∧
        IsFinite (pullback.snd f.hom.hom.left η[H.X].left) := by
  obtain ⟨e, he⟩ := exists_iso_kernel_left f
  have h : pullback.snd f.hom.hom.left η[H.X].left = e.inv ≫ (Grp.kernel f).X.hom := by
    rw [← he, Iso.inv_hom_id_assoc]
  refine and_congr_right fun _ => ⟨fun hk => ?_, fun hk => ?_⟩
  · rw [h]
    infer_instance
  · rw [← he]
    infer_instance

/-- An isomorphism of group schemes is an isogeny: it is surjective and its kernel is the trivial
group scheme. -/
theorem isIsogeny_of_isIso (f : G ⟶ H) [IsIso f] : IsIsogeny f := by
  have h1 : IsIso f.hom.hom :=
    inferInstanceAs (IsIso ((Grp.forget (Over (Spec (CommRingCat.of K)))).map f))
  have h2 : IsIso f.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget (Spec (CommRingCat.of K))).map f.hom.hom))
  exact isIsogeny_of_fppf f (isFinite_kernel_hom_of_isIso f)

/-- Degenerate case: an isomorphism of group schemes, for instance the identity of a group
scheme, is a trivial central cover. -/
theorem isTrivialCentralCover_of_isIso (f : G ⟶ H) [IsIso f] : IsTrivialCentralCover f := by
  refine ⟨⟨isIsogeny_of_isIso f, fun T x g hx => ?_⟩, inferInstance⟩
  have h1 : IsIso f.hom.hom :=
    inferInstanceAs (IsIso ((Grp.forget (Over (Spec (CommRingCat.of K)))).map f))
  have h2 : (1 : T ⟶ G.X) ≫ f.hom.hom = 1 := map_one (IsMonHom.monoidHom f.hom.hom T)
  have hx1 : x = 1 := (cancel_mono f.hom.hom).1 (hx.trans h2.symm)
  rw [hx1, one_mul, mul_one]

/-- The identity of a group scheme is a trivial central cover. -/
theorem isTrivialCentralCover_id (G : Grp (Over (Spec (CommRingCat.of K)))) :
    IsTrivialCentralCover (𝟙 G) :=
  isTrivialCentralCover_of_isIso (𝟙 G)

/-- The condition on points says that the kernel of `f`, as a group scheme, lies in the centre:
an isogeny `f` is central exactly when, for every scheme `T` over `K`, the image in `G(T)` of
every `T`-point of the group scheme `ker f` commutes with every element of `G(T)`. -/
theorem isCentralIsogeny_iff_kernel (f : G ⟶ H) :
    IsCentralIsogeny f ↔ IsIsogeny f ∧
      ∀ (T : Over (Spec (CommRingCat.of K))) (x : T ⟶ (Grp.kernel f).X) (g : T ⟶ G.X),
        (x ≫ (pullback.fst f (Grp.unitHom H)).hom.hom) * g =
          g * (x ≫ (pullback.fst f (Grp.unitHom H)).hom.hom) := by
  refine and_congr_right fun _ => ⟨fun h T x g => h T _ g ?_, fun h T y g hy => ?_⟩
  · have hx : IsMonHom.monoidHom (pullback.fst f (Grp.unitHom H)).hom.hom T x ∈
        (IsMonHom.monoidHom f.hom.hom T).ker := by
      rw [← Grp.range_fst_unitHom_points f T]
      exact ⟨x, rfl⟩
    exact hx
  · have hy' : y ∈ (IsMonHom.monoidHom (pullback.fst f (Grp.unitHom H)).hom.hom T).range := by
      rw [Grp.range_fst_unitHom_points f T]
      exact hy
    obtain ⟨x, rfl⟩ := hy'
    exact h T x g

/-- The condition on points says that the kernel lies in the centre of `G` as a functor: an
isogeny `f` is central exactly when every `T`-point `x` of the kernel is a `T`-point of the
centre, one whose restriction along every morphism `u : T' ⟶ T` commutes with every `T'`-point
of `G`. -/
theorem isCentralIsogeny_iff_restrict (f : G ⟶ H) :
    IsCentralIsogeny f ↔ IsIsogeny f ∧
      ∀ (T : Over (Spec (CommRingCat.of K))) (x : T ⟶ G.X), x ≫ f.hom.hom = 1 →
        ∀ (T' : Over (Spec (CommRingCat.of K))) (u : T' ⟶ T) (g : T' ⟶ G.X),
          (u ≫ x) * g = g * (u ≫ x) := by
  refine and_congr_right fun _ => ⟨fun h T x hx T' u g => h T' (u ≫ x) g ?_, fun h T x g hx => ?_⟩
  · rw [Category.assoc, hx, MonObj.comp_one]
  · have h1 := h T x hx T (𝟙 T) g
    rwa [Category.id_comp] at h1

/-- An isogeny from a commutative group scheme is central. -/
theorem isCentralIsogeny_of_isCommMonObj (f : G ⟶ H) (hf : IsIsogeny f) [IsCommMonObj G.X] :
    IsCentralIsogeny f :=
  ⟨hf, fun _ x g _ => mul_comm x g⟩

end General

section MultiplicativeGroup

variable (K : Type u) [Field K]

/-- The multiplicative group over a field is a connected algebraic group, the kind of group of
the source: it is of finite type over the field and its underlying space is connected. -/
theorem multiplicativeGroupOver_connected_algebraic :
    LocallyOfFiniteType (multiplicativeGroupOver K).X.hom ∧
      QuasiCompact (multiplicativeGroupOver K).X.hom ∧
      ConnectedSpace (multiplicativeGroupOver K).X.left := by
  have h := locallyOfFinitePresentation_multiplicativeGroupOver K
  refine ⟨inferInstance, ?_, connectedSpace_multiplicativeGroupOver K⟩
  change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K))))
  infer_instance

/-- The `n`-th power map of the multiplicative group over a field, `n ≠ 0`, is an isogeny of
connected algebraic groups: it is flat, surjective and of finite presentation, and it is a
finite morphism, so that its kernel `μ_n` is finite. -/
theorem isIsogeny_multiplicativeGroupPow {n : ℤ} (hn : n ≠ 0) :
    IsIsogeny (multiplicativeGroupPow K n) :=
  have := flat_multiplicativeGroupPow K hn
  have := surjective_multiplicativeGroupPow K hn
  have := locallyOfFinitePresentation_multiplicativeGroupPow K hn
  isIsogeny_of_fppf _ (isFinite_kernel_hom_of_isFinite _ (isFinite_multiplicativeGroupPow K hn))

/-- The `n`-th power map of the multiplicative group, `n ≠ 0`, is a central isogeny: the
multiplicative group is a central cover of itself with kernel `μ_n`. -/
theorem isCentralIsogeny_multiplicativeGroupPow {n : ℤ} (hn : n ≠ 0) :
    IsCentralIsogeny (multiplicativeGroupPow K n) :=
  have := isCommMonObj_multiplicativeGroupOver K
  isCentralIsogeny_of_isCommMonObj _ (isIsogeny_multiplicativeGroupPow K hn)

/-- The inclusion of the trivial subgroup into the multiplicative group is not an isogeny: its
kernel is trivial, but it is not surjective. -/
theorem not_isIsogeny_unitHom : ¬ IsIsogeny (Grp.unitHom (multiplicativeGroupOver K)) :=
  fun h => not_surjective_unit_multiplicativeGroupOver K (surjective_left_of_isIsogeny _ h)

/-- The homomorphism from the multiplicative group to the trivial group is not an isogeny: it is
surjective, but its kernel, the multiplicative group itself, is not finite. -/
theorem not_isIsogeny_toTrivial
    (z : multiplicativeGroupOver K ⟶ Grp.mk (𝟙_ (Over (Spec (CommRingCat.of K))))) :
    ¬ IsIsogeny z := by
  intro h
  have hz : z = z ≫ Grp.unitHom (Grp.mk (𝟙_ (Over (Spec (CommRingCat.of K))))) :=
    (Grp.isZero_trivial _).eq_of_tgt _ _
  have h2 : IsFinite (Grp.kernel (z ≫ Grp.unitHom (Grp.mk
      (𝟙_ (Over (Spec (CommRingCat.of K))))))).X.hom := by
    rw [← hz]
    exact h.2
  exact not_isFinite_multiplicativeGroupOver K ((isFinite_kernel_hom_trivial_iff z).1 h2)

/-- The inversion `x ↦ x⁻¹` of the multiplicative group, its power map of exponent `-1`, is a
trivial central cover: it is an isomorphism, being its own inverse. -/
theorem isTrivialCentralCover_multiplicativeGroupPow_neg_one :
    IsTrivialCentralCover (multiplicativeGroupPow K (-1)) :=
  have := isIso_multiplicativeGroupPow_neg_one K
  isTrivialCentralCover_of_isIso _

/-- The squaring map of the multiplicative group over the rational numbers is a central
isogeny, but the central cover is not trivial: the points `1` and `-1` have the same square. -/
theorem not_isTrivialCentralCover_multiplicativeGroupPow_two :
    IsCentralIsogeny (multiplicativeGroupPow ℚ 2) ∧
      ¬ IsTrivialCentralCover (multiplicativeGroupPow ℚ 2) := by
  refine ⟨isCentralIsogeny_multiplicativeGroupPow ℚ two_ne_zero, fun h => ?_⟩
  have hiso : IsIso (multiplicativeGroupPow ℚ 2) := h.2
  have h1 : IsIso (multiplicativeGroupPow ℚ 2).hom.hom :=
    inferInstanceAs (IsIso ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
      (multiplicativeGroupPow ℚ 2)))
  have h2 : unitPoint (-1 : ℚˣ) ≫ (multiplicativeGroupPow ℚ 2).hom.hom =
      unitPoint (1 : ℚˣ) ≫ (multiplicativeGroupPow ℚ 2).hom.hom := by
    rw [unitPoint_comp_multiplicativeGroupPow, unitPoint_comp_multiplicativeGroupPow]
    congr 1
  have h3 : (-1 : ℚˣ) = 1 := unitPoint_injective ((cancel_mono _).1 h2)
  have h4 : (-1 : ℚ) = 1 := congrArg Units.val h3
  norm_num at h4

end MultiplicativeGroup

section RootsOfUnity

variable (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Surjectivity on the underlying spaces is not enough: over a field of characteristic `p`, the
homomorphism from the trivial group to `μ_p` is surjective on the underlying spaces and its
kernel is finite, but it is not surjective as a homomorphism of group schemes, so it is not an
isogeny. -/
theorem not_isIsogeny_unitHom_rootsOfUnityGroup :
    Surjective (Grp.unitHom (rootsOfUnityGroup K p)).hom.hom.left ∧
      IsFinite (Grp.kernel (Grp.unitHom (rootsOfUnityGroup K p))).X.hom ∧
      ¬ IsIsogeny (Grp.unitHom (rootsOfUnityGroup K p)) := by
  refine ⟨surjective_unit_rootsOfUnityGroup K p, isFinite_kernel_hom_unitHom _, fun h => ?_⟩
  obtain ⟨T', g, b, hflat, hsurj, -, hgb⟩ := h.1 (rootsOfUnityGroup K p).X (𝟙 _)
  exact not_exists_lift_unit_rootsOfUnityGroup K p ⟨T', g, b, hflat, hsurj, hgb⟩

end RootsOfUnity

section ConstantGroup

variable (K : Type u) [Field K] (Γ : Type) [DecidableEq Γ] [Fintype Γ] [Group Γ]

/-- The homomorphism from the constant group scheme of a finite group to the trivial group is an
isogeny: it is surjective and its kernel, the constant group scheme, is finite. -/
theorem isIsogeny_constantGroup_toTrivial
    (z : constantGroup K Γ ⟶ Grp.mk (𝟙_ (Over (Spec (CommRingCat.of K))))) : IsIsogeny z := by
  refine ⟨exists_fppf_lift_of_trivial z flat_constantGroup
    locallyOfFinitePresentation_constantGroup, ?_⟩
  have hz : z = z ≫ Grp.unitHom (Grp.mk (𝟙_ (Over (Spec (CommRingCat.of K))))) :=
    (Grp.isZero_trivial _).eq_of_tgt _ _
  rw [hz]
  exact (isFinite_kernel_hom_trivial_iff z).2 isFinite_constantGroup

variable {Γ}

/-- An isogeny that is not central: for a finite group with two elements that do not commute,
the isogeny from its constant group scheme to the trivial group is not central, since its
kernel is the whole group scheme, which is not commutative. -/
theorem not_isCentralIsogeny_constantGroup_toTrivial {σ τ : Γ} (h : σ * τ ≠ τ * σ)
    (z : constantGroup K Γ ⟶ Grp.mk (𝟙_ (Over (Spec (CommRingCat.of K))))) :
    ¬ IsCentralIsogeny z :=
  fun hz => constantPoint_mul_ne h
    (hz.2 _ (constantPoint σ) (constantPoint τ) (toUnit_unique _ _))

/-- The isogeny from the constant group scheme of the symmetric group on three letters to the
trivial group is an isogeny and is not central. -/
theorem isIsogeny_not_isCentralIsogeny_perm
    (z : constantGroup K (Equiv.Perm (Fin 3)) ⟶
      Grp.mk (𝟙_ (Over (Spec (CommRingCat.of K))))) :
    IsIsogeny z ∧ ¬ IsCentralIsogeny z :=
  ⟨isIsogeny_constantGroup_toTrivial K _ z,
    not_isCentralIsogeny_constantGroup_toTrivial K
      (σ := Equiv.swap 0 1) (τ := Equiv.swap 1 2) (by decide) z⟩

end ConstantGroup

end AlgebraicGeometry.GroupScheme.IsogenySanity
