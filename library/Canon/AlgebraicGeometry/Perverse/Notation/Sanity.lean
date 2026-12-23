import Canon.AlgebraicGeometry.Perverse.Notation
import Canon.AlgebraicGeometry.Perverse.SixFunctor.Sanity
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Complex.Cardinality

universe u

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.FourFunctorFormalism

variable {C : Type*} [Category* C] {D : C → Type*} [∀ X, Category* (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (F : FourFunctorFormalism C D)

/-- `i° ∘ τ° ≅ (τ ∘ i)^*`: the shifts `[1]` and `[-1]` cancel. -/
theorem nonempty_constantFamily_comp_diagonalRestriction {X Y Z : C} (τ : X ⟶ Y) (i : Z ⟶ X) :
    Nonempty (F.constantFamily τ ⋙ F.diagonalRestriction i ≅ F.pullback (i ≫ τ)) :=
  ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (F.pullback τ)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((F.pullback i).commShiftIso (1 : ℤ)) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.pullback i) (shiftFunctorCompIsoId (D Z) (1 : ℤ) (-1) (by omega)) ≪≫
      Functor.rightUnitor _) ≪≫ (F.pullbackComp i τ).symm⟩

variable [∀ X, IsTriangulated (D X)] (t : ∀ X, TStructure (D X))

/-- `ᵗ(𝟙)_*` is the identity on the heart. -/
theorem nonempty_heartPushforward_id_obj_iso (X : C) (A : (t X).heart.FullSubcategory) :
    Nonempty (((F.heartPushforward t (𝟙 X)).obj A).obj ≅ A.obj) :=
  ⟨(t X).heart.ι.mapIso (((t X).homology 0).mapIso ((F.pushforwardId X).app A.obj)) ≪≫
    (pHeart_id_obj_iso (t X) A).some⟩

/-- `ᵗ(𝟙)_!` is the identity on the heart. -/
theorem nonempty_heartPushforwardProper_id_obj_iso (X : C) (A : (t X).heart.FullSubcategory) :
    Nonempty (((F.heartPushforwardProper t (𝟙 X)).obj A).obj ≅ A.obj) :=
  ⟨(t X).heart.ι.mapIso (((t X).homology 0).mapIso ((F.pushforwardProperId X).app A.obj)) ≪≫
    (pHeart_id_obj_iso (t X) A).some⟩

/-- `ᵗ(𝟙)^*` is the identity on the heart. -/
theorem nonempty_heartPullback_id_obj_iso (X : C) (A : (t X).heart.FullSubcategory) :
    Nonempty (((F.heartPullback t (𝟙 X)).obj A).obj ≅ A.obj) :=
  ⟨(t X).heart.ι.mapIso (((t X).homology 0).mapIso ((F.pullbackId X).app A.obj)) ≪≫
    (pHeart_id_obj_iso (t X) A).some⟩

/-- `ᵗ(𝟙)^!` is the identity on the heart. -/
theorem nonempty_heartPullbackShriek_id_obj_iso (X : C) (A : (t X).heart.FullSubcategory) :
    Nonempty (((F.heartPullbackShriek t (𝟙 X)).obj A).obj ≅ A.obj) :=
  ⟨(t X).heart.ι.mapIso (((t X).homology 0).mapIso ((F.pullbackShriekId X).app A.obj)) ≪≫
    (pHeart_id_obj_iso (t X) A).some⟩

/-- `R^0f_*A = f_*A` when `Rf_*A` lies in the heart. -/
theorem nonempty_heartPushforward_obj_iso {X Y : C} (f : X ⟶ Y)
    (A : (t X).heart.FullSubcategory) (h : (t Y).heart ((F.pushforward f).obj A.obj)) :
    Nonempty (((F.heartPushforward t f).obj A).obj ≅ (F.pushforward f).obj A.obj) :=
  pHeart_obj_iso_of_mem_heart _ _ _ A h

/-- `R^0f_!A = f_!A` when `Rf_!A` lies in the heart. -/
theorem nonempty_heartPushforwardProper_obj_iso {X Y : C} (f : X ⟶ Y)
    (A : (t X).heart.FullSubcategory) (h : (t Y).heart ((F.pushforwardProper f).obj A.obj)) :
    Nonempty (((F.heartPushforwardProper t f).obj A).obj ≅ (F.pushforwardProper f).obj A.obj) :=
  pHeart_obj_iso_of_mem_heart _ _ _ A h

/-- `ᵒf^*A = f^*A` when `f^*A` lies in the heart (`f^*` t-exact). -/
theorem nonempty_heartPullback_obj_iso {X Y : C} (f : X ⟶ Y)
    (A : (t Y).heart.FullSubcategory) (h : (t X).heart ((F.pullback f).obj A.obj)) :
    Nonempty (((F.heartPullback t f).obj A).obj ≅ (F.pullback f).obj A.obj) :=
  pHeart_obj_iso_of_mem_heart _ _ _ A h

/-- `ᵒf^!A = f^!A` when `f^!A` lies in the heart. -/
theorem nonempty_heartPullbackShriek_obj_iso {X Y : C} (f : X ⟶ Y)
    (A : (t Y).heart.FullSubcategory) (h : (t X).heart ((F.pullbackShriek f).obj A.obj)) :
    Nonempty (((F.heartPullbackShriek t f).obj A).obj ≅ (F.pullbackShriek f).obj A.obj) :=
  pHeart_obj_iso_of_mem_heart _ _ _ A h

/-- Forget-supports `Rf_! ⟶ Rf_*` induces `ᵗf_! ⟶ ᵗf_*` (in particular `R^0f_! ⟶ R^0f_*`). -/
theorem nonempty_heartPushforwardProper_to_heartPushforward {X Y : C} (f : X ⟶ Y) :
    Nonempty (F.heartPushforwardProper t f ⟶ F.heartPushforward t f) :=
  ⟨Functor.whiskerLeft (t X).heart.ι
    (Functor.whiskerRight (F.forgetSupports f) ((t Y).homology 0))⟩

/-- Leray: `H^i(Z, K) = ℍ^i(Z, u^*K) ≅ ℍ^i(X, Ru_*u^*K)`. -/
theorem nonempty_hypercohomology_iso_pushforward [HasTerminal C] (t₀ : TStructure (D (⊤_ C)))
    {Z X : C} (u : Z ⟶ X) (K : D X) (i : ℤ) :
    Nonempty (F.hypercohomology t₀ u K i ≅
      F.hypercohomology t₀ (𝟙 X) ((F.pushforward u).obj ((F.pullback u).obj K)) i) :=
  ⟨(t₀.homology i).mapIso
    (eqToIso (congrArg (fun g => (F.pushforward g).obj ((F.pullback u).obj K))
        (terminal.hom_ext (terminal.from Z) (u ≫ terminal.from X))) ≪≫
      (F.pushforwardComp u (terminal.from X)).app _ ≪≫
      (F.pushforward (terminal.from X)).mapIso ((F.pullbackId X).app _).symm)⟩

end CategoryTheory.Triangulated.FourFunctorFormalism

namespace CategoryTheory.Triangulated.SixFunctorExample

variable (C : Type*) [Category* C] {E : Type*} [Category* E] [Preadditive E] [HasZeroObject E]
  [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] [IsTriangulated E]
  (t : TStructure E)

/-- Cohomological grading of `H^i(Z, -)`: in the constant formalism, `H^1(Z, K[-1]) ≅ K` for
`K` in the heart. -/
theorem nonempty_hypercohomology_const_one_shift_iso [HasTerminal C] {Z X : C} (u : Z ⟶ X)
    (K : E) (hK : t.heart K) :
    Nonempty (((const C E).hypercohomology t u (K⟦(-1 : ℤ)⟧) 1).obj ≅ K) := by
  obtain ⟨h₁, h₂⟩ := (t.mem_heart_iff _).1 hK
  exact ⟨(t.truncGELE 0 0).mapIso ((shiftFunctorCompIsoId E (-1 : ℤ) 1 (by omega)).app K) ≪≫
    (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app K)) ≪≫ (asIso ((t.truncGEπ 0).app K)).symm⟩

/-- In the constant formalism `τ°K = K[1]` has cohomology `K` in degree `-1`. -/
theorem nonempty_constantFamily_const_homology_iso {X Y : C} (τ : X ⟶ Y) (K : E)
    (hK : t.heart K) :
    Nonempty (((t.homology (-1)).obj (((const C E).constantFamily τ).obj K)).obj ≅ K) := by
  obtain ⟨h₁, h₂⟩ := (t.mem_heart_iff _).1 hK
  exact ⟨(t.truncGELE 0 0).mapIso ((shiftFunctorCompIsoId E (1 : ℤ) (-1) (by omega)).app K) ≪≫
    (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app K)) ≪≫ (asIso ((t.truncGEπ 0).app K)).symm⟩

/-- In the constant formalism `i°K = K[-1]` has cohomology `K` in degree `1`. -/
theorem nonempty_diagonalRestriction_const_homology_iso {X Y : C} (i : X ⟶ Y) (K : E)
    (hK : t.heart K) :
    Nonempty (((t.homology 1).obj (((const C E).diagonalRestriction i).obj K)).obj ≅ K) := by
  obtain ⟨h₁, h₂⟩ := (t.mem_heart_iff _).1 hK
  exact ⟨(t.truncGELE 0 0).mapIso ((shiftFunctorCompIsoId E (-1 : ℤ) 1 (by omega)).app K) ≪≫
    (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app K)) ≪≫ (asIso ((t.truncGEπ 0).app K)).symm⟩

end CategoryTheory.Triangulated.SixFunctorExample

namespace AlgebraicGeometry

/-- `H^0(X/S, F) = R^0f_*F ≅ f_*F`. -/
theorem Scheme.Modules.nonempty_higherDirectImage_zero_iso {X S : Scheme.{u}} (f : X ⟶ S)
    [HasInjectiveResolutions X.Modules] :
    Nonempty (Scheme.Modules.higherDirectImage f 0 ≅ Scheme.Modules.pushforward f) := by
  have : PreservesFiniteLimits (Scheme.Modules.pushforward f) := ⟨fun _ _ _ => inferInstance⟩
  exact ⟨Functor.rightDerivedZeroIsoSelf _⟩

/-- `H^{n+1}(X/S, I) = 0` for an injective `𝒪_X`-module `I`. -/
theorem Scheme.Modules.isZero_higherDirectImage_succ_obj_injective {X S : Scheme.{u}}
    (f : X ⟶ S) [HasInjectiveResolutions X.Modules] (n : ℕ) (I : X.Modules) [Injective I] :
    IsZero ((Scheme.Modules.higherDirectImage f (n + 1)).obj I) :=
  Functor.isZero_rightDerived_obj_injective_succ _ n I

variable {P : Scheme.{0}ᵒᵖ ⥤ Type u} {H : P.obj (Opposite.op (Spec (.of ℂ)))}

/-- `H_T` for `T = Spec ℂ` over `S` through `A ⊆ ℂ` is `H` itself. -/
theorem SpreadOut.pullback_spec_complex (s : SpreadOut P H) :
    s.pullback (Spec.map (CommRingCat.ofHom s.base.subtype)) = H :=
  s.map_model

/-- The base ring of a spread-out is never all of `ℂ` (it is countable). -/
theorem SpreadOut.base_ne_top (s : SpreadOut P H) : s.base ≠ ⊤ := by
  intro h
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 s.finiteType
  have h1 : Cardinal.mk s.base ≤ Cardinal.aleph0 :=
    (Cardinal.mk_le_of_surjective hg).trans (MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  rw [h, Cardinal.mk_congr (Subring.topEquiv (R := ℂ)).toEquiv, Cardinal.mk_complex] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

/-- `H_T` is functorial in `T`: for `h : T' ⟶ T` over `g : T ⟶ S`, `H_{T'} = h^*H_T`. -/
theorem SpreadOut.pullback_comp (s : SpreadOut P H) {T T' : Scheme.{0}}
    (h : T' ⟶ T) (g : T ⟶ Spec (.of s.base)) :
    s.pullback (h ≫ g) = P.map h.op (s.pullback g) := by
  simp [SpreadOut.pullback]

/-- For global functions (`P = Γ`) and `H` the point `i` of `𝔸¹(ℂ)`, the law `H_S ⊗_A ℂ = H`
forces `i ∈ A`; in particular `A ≠ ℤ` (the base `⊥`). -/
theorem SpreadOut.I_mem_base_and_ne_bot
    (s : SpreadOut (Scheme.Γ ⋙ forget CommRingCat) ((Scheme.ΓSpecIso (.of ℂ)).inv Complex.I)) :
    Complex.I ∈ s.base ∧ s.base ≠ ⊥ := by
  have h := congrArg (Scheme.ΓSpecIso (.of ℂ)).hom s.map_model
  change ((Spec.map (CommRingCat.ofHom s.base.subtype)).appTop ≫
    (Scheme.ΓSpecIso (.of ℂ)).hom) s.model = _ at h
  rw [Scheme.ΓSpecIso_naturality] at h
  simp only [Iso.inv_hom_id_apply] at h
  have hI : Complex.I ∈ s.base :=
    (congrArg (· ∈ s.base) h).mp ((Scheme.ΓSpecIso (.of s.base)).hom s.model).2
  refine ⟨hI, fun hb => ?_⟩
  rw [hb] at hI
  obtain ⟨n, hn⟩ := Subring.mem_bot.1 hI
  simpa using congrArg Complex.im hn

end AlgebraicGeometry

namespace CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] (X Y : C)

/-- A morphism `X ⟶ Y[1]` is a class of `Hom^•(X, Y)` in degree `1` (cohomological grading). -/
theorem GradedShiftedHom.exists_apply_one_eq (f : X ⟶ Y⟦(1 : ℤ)⟧) :
    ∃ x : GradedShiftedHom X Y, x 1 = f :=
  ⟨DirectSum.of _ 1 f, DirectSum.of_eq_same _ _⟩

/-- `Hom^•(X, Y)` is a direct sum, not a product: each class has finitely many components. -/
theorem GradedShiftedHom.exists_finset (x : GradedShiftedHom X Y) :
    ∃ s : Finset ℤ, ∀ n ∉ s, x n = 0 := by
  classical
  exact ⟨x.support, fun n hn => DFinsupp.notMem_support_iff.1 hn⟩

end CategoryTheory
