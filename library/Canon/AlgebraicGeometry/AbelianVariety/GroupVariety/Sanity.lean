import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Canon.Lemmas.AlgebraicGeometry.ClosurePoints
import Canon.Lemmas.AlgebraicGeometry.SmallGroupSchemes
import Canon.Lemmas.FurtherNotions.AbelianVariety.Properties
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

open SmallGroupSchemes

universe u

variable {k : Type u} [Field k]

/-- Degenerate case: the one-point scheme `Spec k` with its unique group structure is a group
variety.
Catalogue: nt-def-algebraic-group-group-variety. -/
theorem isGroupVariety_tensorUnit : IsGroupVariety (𝟙_ (Over (Spec (.of k)))) := by
  have : GeometricallyReduced (𝟙 (Spec (.of k))) := ⟨fun K _ y Z fst snd h ↦ by
    have := h.isIso_snd_of_isIso
    exact isReduced_of_isOpenImmersion snd⟩
  have : IsPrevariety (𝟙 (Spec (.of k))) := by constructor
  have : IsAlgebraicVariety (𝟙 (Spec (.of k))) := by constructor
  exact { toIsAlgebraicVariety := this }

/-- The one-point group variety `Spec k` is an abelian variety (of dimension zero).
Catalogue: nt-def-abelian-variety-2. -/
theorem isAbelianVariety_tensorUnit : IsAbelianVariety (𝟙_ (Over (Spec (.of k)))) :=
  have hG := isGroupVariety_tensorUnit (k := k)
  have hP : IsProper (𝟙 (Spec (.of k))) := inferInstance
  have hC : ConnectedSpace (Spec (.of k)) := inferInstance
  { hG, hP with connectedSpace := hC }

/-- Non-instance: over `𝔽₂` the group scheme `μ₂ = Spec 𝔽₂[x]/(x² - 1)` is not a group variety,
since `x + 1` is a nonzero nilpotent (it is not reduced).
Catalogue: nt-def-algebraic-group-group-variety. -/
theorem not_isGroupVariety_muTwo_zmodTwo : ¬ IsGroupVariety (muTwo (ZMod 2)) := by
  intro h
  have : Subsingleton (Spec (.of (ZMod 2))) := inferInstanceAs (Subsingleton (PrimeSpectrum _))
  have hred : IsReduced (muTwo (ZMod 2)).left :=
    self_of_isIntegral_of_geometrically
      (GeometricallyReduced.geometrically_isReduced (f := (muTwo (ZMod 2)).hom))
  have hA := (affine_isReduced_iff _).mp hred
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let x : muTwoRing (ZMod 2) := MonoidAlgebra.single g 1 + 1
  have hgg : g * g = 1 := by decide
  have h2 : (2 : muTwoRing (ZMod 2)) = 0 := by
    have h : (1 + 1 : muTwoRing (ZMod 2)) = 0 := by
      rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_add,
        show (1 + 1 : ZMod 2) = 0 by decide, MonoidAlgebra.single_zero]
    rwa [one_add_one_eq_two] at h
  have hss : (MonoidAlgebra.single g (1 : ZMod 2) : muTwoRing (ZMod 2)) *
      MonoidAlgebra.single g 1 = 1 := by
    rw [MonoidAlgebra.single_mul_single, hgg, _root_.mul_one, ← MonoidAlgebra.one_def]
  have hx : x ^ 2 = 0 := by
    show (MonoidAlgebra.single g (1 : ZMod 2) + 1 : muTwoRing (ZMod 2)) ^ 2 = 0
    rw [add_sq, sq (MonoidAlgebra.single g (1 : ZMod 2) : muTwoRing (ZMod 2)), hss, h2, zero_mul,
      zero_mul, add_zero, one_pow, one_add_one_eq_two, h2]
  have hx0 : x = 0 := hA.eq_zero x ⟨2, hx⟩
  have h11 : (1 : muTwoRing (ZMod 2)) = -1 :=
    eq_neg_of_add_eq_zero_left (one_add_one_eq_two.trans h2)
  have : MonoidAlgebra.single g (1 : ZMod 2) = MonoidAlgebra.single 1 1 := by
    rw [← MonoidAlgebra.one_def, h11]; exact eq_neg_of_add_eq_zero_left hx0
  exact absurd ((MonoidAlgebra.single_left_inj one_ne_zero).mp this) (by decide)

/-- Non-instance: over `ℚ` the group scheme `μ₂ = Spec ℚ[x]/(x² - 1)` (two points) is a finite
group scheme but not an abelian variety: it is not connected, since `(1 + x)/2` is an idempotent
other than `0` and `1`.
Catalogue: nt-def-abelian-variety-2. -/
theorem not_isAbelianVariety_muTwo_rat : ¬ IsAbelianVariety (muTwo ℚ) := by
  intro h
  have hc : ConnectedSpace (PrimeSpectrum (muTwoRing ℚ)) := h.connectedSpace
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg : g ≠ 1 := by decide
  let e : muTwoRing ℚ := MonoidAlgebra.single 1 (1 / 2) + MonoidAlgebra.single g (1 / 2)
  have he : IsIdempotentElem e := by
    have hgg : g * g = 1 := by decide
    have hs : ∀ m : Multiplicative (ZMod 2),
        (MonoidAlgebra.single m (1 / 2 * (1 / 2) : ℚ) : muTwoRing ℚ) +
          MonoidAlgebra.single m (1 / 2 * (1 / 2) : ℚ) = MonoidAlgebra.single m (1 / 2 : ℚ) :=
      fun m ↦ by rw [← MonoidAlgebra.single_add]; norm_num
    show e * e = e
    simp only [e, add_mul, mul_add, MonoidAlgebra.single_mul_single, _root_.one_mul,
      _root_.mul_one, hgg]
    rw [← hs 1, ← hs g]
    abel
  have key : ∀ f : muTwoRing ℚ, IsIdempotentElem f →
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (muTwoRing ℚ))) = ∅ → f = 0 := by
    intro f hf hf0
    obtain ⟨n, hn⟩ := (PrimeSpectrum.basicOpen_eq_bot_iff f).mp
      (TopologicalSpace.Opens.coe_eq_empty.mp hf0)
    rw [← hf.pow_succ_eq n, pow_succ, hn, zero_mul]
  have hcl : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (muTwoRing ℚ))) := by
    rw [← PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply ⟨e, he⟩]
    exact (PrimeSpectrum.isIdempotentElemEquivClopens ⟨e, he⟩).isClopen
  have hcoeff : ∀ m, (e.coeff m : ℚ) = if m = 1 ∨ m = g then 1 / 2 else 0 := by
    intro m
    simp only [e, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_apply]
    by_cases h1 : m = 1
    · subst h1; simp only [↓reduceIte, one_div, hg, add_zero, hg.symm, or_false]
    · by_cases h2 : m = g
      · subst h2; simp only [hg.symm, ↓reduceIte, one_div, zero_add, hg, or_true]
      · simp only [Ne.symm h1, ↓reduceIte, Ne.symm h2, add_zero, h1, h2, or_self]
  rcases isClopen_iff.mp hcl with h0 | h1
  · have := congrArg (fun y : muTwoRing ℚ ↦ y.coeff 1) (key e he h0)
    simp only [hcoeff] at this
    norm_num at this
  · have hz : (PrimeSpectrum.basicOpen (1 - e) : Set (PrimeSpectrum (muTwoRing ℚ))) = ∅ := by
      rw [PrimeSpectrum.basicOpen_eq_zeroLocus_of_isIdempotentElem _ he.one_sub, sub_sub_cancel]
      have := PrimeSpectrum.basicOpen_eq_zeroLocus_compl e
      rw [h1] at this
      exact Set.compl_univ_iff.mp this.symm
    have h1e : e = 1 := (sub_eq_zero.mp (key _ he.one_sub hz)).symm
    have := congrArg (fun y : muTwoRing ℚ ↦ y.coeff g) h1e
    simp only [hcoeff, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, hg.symm] at this
    norm_num at this

/-- Instance: over a field where `2` is invertible `μ₂` is a group variety, though not a
connected one. -/
theorem isGroupVariety_muTwo (h2 : (2 : k) ≠ 0) : IsGroupVariety (muTwo k) := by
  have := isFinite_muTwo k
  have := geometricallyReduced_muTwo k h2
  have : IsPrevariety (muTwo k).hom := by constructor
  have : IsAlgebraicVariety (muTwo k).hom := by constructor
  exact { toIsAlgebraicVariety := this }

/-- Instance: the multiplicative group is a group variety. -/
theorem isGroupVariety_multiplicativeGroupOver :
    IsGroupVariety (GroupScheme.multiplicativeGroupOver k).X := by
  have := geometricallyReduced_multiplicativeGroupOver k
  have := GroupScheme.locallyOfFinitePresentation_multiplicativeGroupOver k
  have : IsAffineHom (GroupScheme.multiplicativeGroupOver k).X.hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsPrevariety (GroupScheme.multiplicativeGroupOver k).X.hom := by constructor
  have : IsAlgebraicVariety (GroupScheme.multiplicativeGroupOver k).X.hom := by constructor
  exact { toIsAlgebraicVariety := this }

/-- Non-instance: the multiplicative group is a connected group variety that is no abelian
variety, as it is not proper. -/
theorem not_isAbelianVariety_multiplicativeGroupOver :
    ¬ IsAbelianVariety (GroupScheme.multiplicativeGroupOver k).X :=
  fun h => not_isProper_multiplicativeGroupOver k h.toIsProper

section GroupVariety

/-- **Milne's definition:** a variety with a multiplication, an inversion and a unit is a group
variety exactly if these make its points over the algebraic closure a group. -/
theorem exists_isGroupVariety_iff {V : Over (Spec (.of k))} (m : V ⊗ V ⟶ V) (i : V ⟶ V)
    (e : 𝟙_ _ ⟶ V) :
    let P := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    (∃ G : GrpObj V, G.mul = m ∧ G.inv = i ∧ G.one = e ∧ IsGroupVariety V) ↔
      IsAlgebraicVariety V.hom ∧ ∃ _ : Group (P ⟶ V), (∀ x y : P ⟶ V, x * y = lift x y ≫ m) ∧
        (∀ x : P ⟶ V, x⁻¹ = x ≫ i) ∧ (1 : P ⟶ V) = toUnit P ≫ e := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl, h⟩
    exact ⟨h.toIsAlgebraicVariety, Hom.group, fun _ _ => rfl, fun _ => rfl, rfl⟩
  · rintro ⟨h, G, hm, hi, he⟩
    obtain ⟨H, hm', hi', he'⟩ := exists_grpObj_of_points m i e G (fun x y => (hm x y).symm)
      (fun x => (hi x).symm) he.symm
    exact ⟨H, hm', hi', he', { toIsAlgebraicVariety := h }⟩

/-- A variety is a group variety exactly if its points over the `k`-schemes are groups, functorially
in the `k`-scheme. -/
theorem exists_isGroupVariety_iff_functor (V : Over (Spec (.of k))) :
    (∃ _ : GrpObj V, IsGroupVariety V) ↔ IsAlgebraicVariety V.hom ∧
      ∃ F : (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat.{u}, Nonempty (F ⋙ forget _ ≅ yoneda.obj V) := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨h.toIsAlgebraicVariety, yonedaGrpObj V, ⟨Iso.refl _⟩⟩
  · rintro ⟨h, F, ⟨e⟩⟩
    let := GrpObj.ofRepresentableBy V F (Functor.representableByEquiv.symm e.symm)
    exact ⟨this, { toIsAlgebraicVariety := h }⟩

/-- **Algebraic groups over an algebraically closed field:** a variety with a multiplication and an
inversion is a group variety exactly if these make its `k`-points a group. -/
theorem exists_isGroupVariety_iff_of_isAlgClosed [IsAlgClosed k] {V : Over (Spec (.of k))}
    (m : V ⊗ V ⟶ V) (i : V ⟶ V) :
    (∃ G : GrpObj V, G.mul = m ∧ G.inv = i ∧ IsGroupVariety V) ↔
      IsAlgebraicVariety V.hom ∧ ∃ _ : Group (𝟙_ _ ⟶ V), (∀ x y : 𝟙_ _ ⟶ V, x * y = lift x y ≫ m) ∧
        ∀ x : 𝟙_ _ ⟶ V, x⁻¹ = x ≫ i := by
  constructor
  · rintro ⟨G, rfl, rfl, h⟩
    exact ⟨h.toIsAlgebraicVariety, Hom.group, fun _ _ => rfl, fun _ => rfl⟩
  · rintro ⟨h, G, hm, hi⟩
    obtain ⟨H, hm', hi'⟩ := exists_grpObj_of_isAlgClosed m i G hm hi
    exact ⟨H, hm', hi', { toIsAlgebraicVariety := h }⟩

/-- Over an algebraically closed field the group varieties are the reduced and separated group
schemes of finite type. -/
theorem isGroupVariety_iff_isReduced [IsAlgClosed k] (G : Over (Spec (.of k))) [GrpObj G] :
    IsGroupVariety G ↔ IsReduced G.left ∧ IsSeparated G.hom ∧ LocallyOfFiniteType G.hom ∧
      QuasiCompact G.hom :=
  FurtherNotions.AbelianVariety.isGroupVariety_iff G

variable (G : Over (Spec (.of k))) [GrpObj G] [IsGroupVariety G]

/-- **Group varieties are nonsingular.** -/
theorem smooth_of_isGroupVariety : Smooth G.hom := FurtherNotions.AbelianVariety.smooth G

/-- **Connected group varieties are irreducible and geometrically connected.** -/
theorem irreducibleSpace_of_isGroupVariety [ConnectedSpace G.left] :
    IrreducibleSpace G.left ∧ GeometricallyConnected G.hom := by
  have := FurtherNotions.AbelianVariety.geometricallyIntegral_of_isGroupVariety G
  refine ⟨GeometricallyIrreducible.irreducibleSpace_of_subsingleton G.hom,
    ⟨fun K _ y Z s t h => ?_⟩⟩
  have := GeometricallyIntegral.geometrically_isIntegral _ _ _ h
  infer_instance

end GroupVariety

section AbelianVariety

open FurtherNotions.WeierstrassScheme in
/-- **Elliptic curves are abelian varieties:** the cubic curves in Weierstrass form with invertible
discriminant, with the addition of their points. -/
theorem isAbelianVariety_weierstrass (W : WeierstrassCurve.Projective k) [W.IsElliptic] :
    let := grpObj W
    IsAbelianVariety (curve W) :=
  FurtherNotions.AbelianVariety.isAbelianVariety_curve W

variable {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B] [IsAbelianVariety A] [IsAbelianVariety B]

/-- **Products of abelian varieties are abelian varieties.** -/
theorem isAbelianVariety_tensorObj : IsAbelianVariety (A ⊗ B) := by
  have := FurtherNotions.AbelianVariety.geometricallyIntegral_of_isAbelianVariety A
  have := FurtherNotions.AbelianVariety.geometricallyIntegral_of_isAbelianVariety B
  have : GeometricallyReduced (A ⊗ B).hom := geometricallyReduced_tensorObj
  have : IsProper (A ⊗ B).hom := by dsimp; infer_instance
  have : IsPrevariety (A ⊗ B).hom := by constructor
  have : IsAlgebraicVariety (A ⊗ B).hom := by constructor
  have : IsGroupVariety (A ⊗ B) := by constructor
  have := GeometricallyIrreducible.irreducibleSpace_of_subsingleton B.hom
  have : IrreducibleSpace (A ⊗ B).left := by dsimp; infer_instance
  exact { connectedSpace := inferInstance }

variable (A) in
/-- **Abelian varieties are commutative.** -/
theorem isCommMonObj_of_isAbelianVariety : IsCommMonObj A :=
  FurtherNotions.AbelianVariety.isCommMonObj A

/-- **A morphism of abelian varieties is the composite of a homomorphism with a translation.** -/
theorem exists_isMonHom_comp_mulRight (f : A ⟶ B) :
    ∃ (g : A ⟶ B) (b : 𝟙_ _ ⟶ B), IsMonHom g ∧ f = g ≫ (GrpObj.mulRight b).hom := by
  obtain ⟨g, hg, h⟩ := FurtherNotions.AbelianVariety.exists_isMonHom f
  refine ⟨g, η ≫ f, hg, h.trans ?_⟩
  change _ = g ≫ (𝟙 B * (toUnit B ≫ η ≫ f))
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc g, comp_toUnit]

/-- **A morphism of abelian varieties is a homomorphism if it preserves zero.** So the group law of
an abelian variety is determined by its zero. -/
theorem isMonHom_of_isAbelianVariety {f : A ⟶ B} (h : η ≫ f = η) : IsMonHom f :=
  FurtherNotions.AbelianVariety.isMonHom h

/-- **A morphism from a product of complete varieties to an abelian variety splits** into a sum of
morphisms of the factors, in a unique way if they send the given points to zero. -/
theorem existsUnique_splitting {V W : Over (Spec (.of k))} [IsProper V.hom] [IsProper W.hom]
    [GeometricallyIntegral V.hom] [GeometricallyIntegral W.hom] (h : V ⊗ W ⟶ A) (v : 𝟙_ _ ⟶ V)
    (w : 𝟙_ _ ⟶ W) (h0 : lift v w ≫ h = 1) :
    ∃! p : (V ⟶ A) × (W ⟶ A), v ≫ p.1 = 1 ∧ w ≫ p.2 = 1 ∧ h = (fst V W ≫ p.1) * (snd V W ≫ p.2) :=
  FurtherNotions.AbelianVariety.existsUnique_eq_mul h v w h0

end AbelianVariety

section Translation

variable {G : Over (Spec (.of k))} [GrpObj G]

/-- Degenerate case: right translation by the identity point is the identity of `G`.
Catalogue: nt-con-translation-map-on-an-algebraic-group. -/
theorem mulRight_one_hom : (GrpObj.mulRight (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G)).hom = 𝟙 G := by
  show 𝟙 G * (toUnit G ≫ 1) = 𝟙 G
  rw [MonObj.comp_one, _root_.mul_one]

/-- Right translation sends the identity point `e` to `a`: `t_a(e) = e a = a`.
Catalogue: nt-con-translation-map-on-an-algebraic-group. -/
theorem one_comp_mulRight_hom (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) ≫ (GrpObj.mulRight a).hom = a := by
  show (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) ≫ (𝟙 G * (toUnit G ≫ a)) = a
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique ((1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) ≫ toUnit G) (𝟙 _), Category.id_comp,
    _root_.one_mul]

/-- Right translations compose as `t_a ∘ t_b`-in-diagram-order `= t_{ab}`: first `x ↦ x a`, then
`x ↦ x b`, giving `x ↦ x a b` (left translations would give `t_{ba}`).
Catalogue: nt-con-translation-map-on-an-algebraic-group. -/
theorem mulRight_hom_comp (a b : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (GrpObj.mulRight a).hom ≫ (GrpObj.mulRight b).hom = (GrpObj.mulRight (a * b)).hom := by
  show (𝟙 G * (toUnit G ≫ a)) ≫ (𝟙 G * (toUnit G ≫ b)) = 𝟙 G * (toUnit G ≫ (a * b))
  rw [MonObj.comp_mul, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique ((𝟙 G * (toUnit G ≫ a)) ≫ toUnit G) (toUnit G), _root_.mul_assoc]

/-- `t_a` followed by `t_{inv(a)}` is the identity of `G` (`a⁻¹ = a ≫ ι`).
Catalogue: nt-con-translation-map-on-an-algebraic-group. -/
theorem mulRight_hom_comp_inv (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (GrpObj.mulRight a).hom ≫ (GrpObj.mulRight (a ≫ ι)).hom = 𝟙 G := by
  rw [← Hom.inv_def, mulRight_hom_comp, mul_inv_cancel, mulRight_one_hom]

/-- The inverse of the isomorphism `t_a` is translation by `inv(a) = a ≫ ι`, in agreement with the
source.
Catalogue: nt-con-translation-map-on-an-algebraic-group. -/
theorem mulRight_inv_eq (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (GrpObj.mulRight a).inv = (GrpObj.mulRight (a ≫ ι)).hom := by
  rw [← cancel_epi (GrpObj.mulRight a).hom, Iso.hom_inv_id, mulRight_hom_comp_inv]

end Translation

/-- In characteristic not `2` or `3`, `Y²Z = X³ - Z³` (`a = 0`, `b = -1`,
`4a³ + 27b² = 27 ≠ 0`) is an elliptic curve: its discriminant `-16 · 27` is a unit.
Catalogue: nt-def-elliptic-curve-2. -/
theorem isElliptic_y_sq_eq_x_cube_sub_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) : (⟨0, 0, 0, 0, -1⟩ : WeierstrassCurve K).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have : (-(2 ^ 4 * 3 ^ 3) : K) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2)
    (pow_ne_zero _ h3))
  convert this using 1
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- Non-instance (degenerate): the cuspidal cubic `Y² = X³` (all `aᵢ = 0`, so `Δ = 0`) is not
an elliptic curve.
Catalogue: nt-def-elliptic-curve-2. -/
theorem not_isElliptic_cusp {K : Type*} [Field K] :
    ¬ (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve K).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, neg_zero, sub_self, not_true_eq_false]

/-- Characterisation: two invertible sheaves have the same class in `Pic X` exactly when they are
isomorphic.
Catalogue: nt-def-picard-group. -/
theorem Scheme.Pic.mk_eq_mk_iff {X : Scheme.{u}} (L M : X.Modules) (hL : L.IsInvertible)
    (hM : M.IsInvertible) : Scheme.Pic.mk L hL = Scheme.Pic.mk M hM ↔ Nonempty (L ≅ M) := by
  constructor
  · intro h
    exact ⟨(ObjectProperty.ι _).mapIso (Quotient.exact h).some⟩
  · rintro ⟨e⟩
    exact Quotient.sound ⟨(ObjectProperty.fullyFaithfulι _).preimageIso e⟩

section Family

variable {V T : Scheme.{u}} (f : V ⟶ Spec (.of k)) (g : T ⟶ Spec (.of k))

/-- The zero family has zero members: if `L = 0` on `V ×_k T` then every `L_t` is zero.
Catalogue: nt-con-family-of-invertible-sheaves-parametrized-by-a-base. -/
theorem Scheme.Modules.familyFiber_initial (t : T) :
    Nonempty (IsInitial (Scheme.Modules.familyFiber f g (⊥_ _) t)) :=
  ⟨IsInitial.isInitialObj (Scheme.Modules.pullback _) _ initialIsInitial⟩

/-- A family pulled back from the base is constant on fibres: if `L = q^* M` for a sheaf `M` on
`T`, then `L_t` is pulled back from the point `Spec κ(t) ⟶ T`.
Catalogue: nt-con-family-of-invertible-sheaves-parametrized-by-a-base. -/
theorem Scheme.Modules.familyFiber_pullback (M : T.Modules) (t : T) :
    Nonempty (Scheme.Modules.familyFiber f g
        ((Scheme.Modules.pullback (Scheme.constantFamily f g)).obj M) t ≅
      (Scheme.Modules.pullback ((Scheme.constantFamily f g).fiberToSpecResidueField t ≫
        T.fromSpecResidueField t)).obj M) :=
  ⟨(Scheme.Modules.pullbackComp _ _).app M ≪≫
    (Scheme.Modules.pullbackCongr (Scheme.Hom.fiber_fac _ _)).app M⟩

end Family

end AlgebraicGeometry
