import Canon.Lemmas.ComplementaryLemmas.PathIntegral
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The period map of a path integral

The values of a path integral on loops are those of one linear map on first homology.

## Main results

* `ComplementaryLemmas.exists_primitive`: an additive function of paths which is zero on all loops is the
  difference of the values of a function at the ends.
* `ComplementaryLemmas.eq_zero_of_loopH1_eq_zero`: a linear map on first homology is zero if it is zero on
  the classes of loops.
* `ComplementaryLemmas.IsPathIntegral.existsUnique_periodMap`: there is one linear map on first homology
  which sends the class of every loop to the integral along it.
* `ComplementaryLemmas.IsPathIntegral.periodMap`: this map.
-/

open CategoryTheory Simplicial Topology

noncomputable section

namespace ComplementaryLemmas

variable {X : Type} [TopologicalSpace X]

/-- The class of a loop in the first singular homology with real coefficients. -/
def loopH1 {x : X} (γ : Path x x) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of X) :=
  Hurewicz.loopClass (A₀ := ModuleCat.of ℝ ℝ) (LinearEquiv.refl ℝ ℝ) x
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

/-- An additive function of paths which is zero on all loops is the difference of the values of a
function at the end and at the start. -/
theorem exists_primitive {V : Type*} [AddCommGroup V] {q : ∀ x y : X, Path x y → V}
    (hq : ∀ {x y z : X} (γ : Path x y) (δ : Path y z), q x z (γ.trans δ) = q x y γ + q y z δ)
    (h0 : ∀ (x : X) (γ : Path x x), q x x γ = 0) :
    ∃ F : X → V, ∀ (x y : X) (γ : Path x y), q x y γ = F y - F x := by
  let r (x : X) : X := Quotient.out (Quotient.mk (pathSetoid X) x)
  have hr (x : X) : Joined (r x) x := Quotient.mk_out (s := pathSetoid X) x
  refine ⟨fun x => q (r x) x (hr x).somePath, fun x y γ => ?_⟩
  have hxy : r x = r y := congrArg Quotient.out (Quotient.sound (s := pathSetoid X) ⟨γ⟩)
  have key (z : X) (δ : Path z y) (hz : r x = z) :
      q x y γ = q z y δ - q (r x) x (hr x).somePath := by
    subst hz
    have h1 := h0 _ (((hr x).somePath.trans γ).trans δ.symm)
    have h2 := h0 _ (δ.trans δ.symm)
    rw [hq] at h1 h2
    rw [eq_sub_iff_add_eq', ← hq, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  exact key _ _ hxy

open Hurewicz

/-- The class of a loop in the chains modulo boundaries. -/
theorem homologyι_loopH1 {x : X} (γ : Path x x) :
    ((chains X (ModuleCat.of ℝ ℝ)).homologyι 1).hom (loopH1 γ) =
      (pathClass (ModuleCat.of ℝ ℝ) γ).hom (1 : ℝ) :=
  homologyι_loopClass_mk (A₀ := ModuleCat.of ℝ ℝ) (LinearEquiv.refl ℝ ℝ) γ

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A linear map on first homology is zero if it is zero on the classes of loops. -/
theorem eq_zero_of_loopH1_eq_zero
    {P : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of X) →ₗ[ℝ] V}
    (hP : ∀ (x : X) (γ : Path x x), P (loopH1 γ) = 0) : P = 0 := by
  let K := chains X (ModuleCat.of ℝ ℝ)
  -- extend the map to the chains modulo boundaries
  obtain ⟨g, hg⟩ := (K.homologyι 1).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective (K.homologyι 1)).1 inferInstance))
  obtain ⟨Q, hQ⟩ : ∃ Q : K.opcycles 1 ⟶ ModuleCat.of ℝ V,
      ∀ h : K.homology 1, Q.hom ((K.homologyι 1).hom h) = P h :=
    ⟨ModuleCat.ofHom (LinearMap.comp (M₂ := K.homology 1) P g),
      fun h => congrArg P (LinearMap.congr_fun hg h)⟩
  -- it is the difference of the values of a function at the ends
  obtain ⟨F, hF⟩ := exists_primitive
    (q := fun (x y : X) (γ : Path x y) => Q.hom ((pathClass (ModuleCat.of ℝ ℝ) γ).hom (1 : ℝ)))
    (fun γ δ => by rw [pathClass_trans, ModuleCat.hom_add, LinearMap.add_apply, map_add])
    fun x γ => (congrArg Q.hom (homologyι_loopH1 γ).symm).trans ((hQ _).trans (hP x γ))
  -- so it is zero on cycles
  let J : K.X 0 ⟶ ModuleCat.of ℝ V := Limits.Cofan.IsColimit.desc
    ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan _ 0)
    fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ V (F (TopCat.toSSetObj₀Equiv σ)))
  have hJ (σ) : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫ J =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ V (F (TopCat.toSSetObj₀Equiv σ))) :=
    Limits.Cofan.IsColimit.fac
      ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan _ 0) _ σ
  have hd : K.pOpcycles 1 ≫ Q = K.d 1 0 ≫ J := by
    refine SSet.chainComplex_hom_ext fun σ => ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have h := hF _ _ (simplexPath σ)
    rw [pathClass_simplexPath] at h
    refine h.trans ?_
    rw [← Category.assoc, ι_d_one, Preadditive.sub_comp, hJ, hJ]
    simp
  have h0 : K.homologyπ 1 ≫ K.homologyι 1 ≫ Q = 0 := by
    rw [K.homology_π_ι_assoc, hd, K.iCycles_d_assoc, Limits.zero_comp]
  refine LinearMap.ext fun h => ?_
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 1)).1 inferInstance h
  exact (hQ _).symm.trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0) w)

namespace IsPathIntegral

variable {I : ∀ x y : X, Path x y → V}

omit [Module ℝ V] in
/-- The integrals along the edges of a singular triangle. -/
theorem triangle (hI : IsPathIntegral I) (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    I _ _ (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ)) =
      I _ _ (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)) +
        I _ _ (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) := by
  let f := (TopCat.of X).toSSetObjEquiv _ τ
  have h := hI.eq_of_homotopic (edgePath_homotopic.map f)
  rw [Path.map_trans, hI.trans] at h
  have e (i j k : Fin 3) (hj hk) : I _ _ (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)) =
      I _ _ ((edgePath i j k hj hk).map f.continuous) := congr I _ _ fun _ => rfl
  rw [e 0 1 2 rfl rfl, e 1 0 2 rfl rfl, e 2 0 1 rfl rfl]
  exact h.symm

/-- There is exactly one linear map on first homology which sends the class of every loop to the
integral along it. -/
theorem existsUnique_periodMap (hI : IsPathIntegral I) :
    ∃! P : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of X) →ₗ[ℝ] V,
      ∀ (x : X) (γ : Path x x), P (loopH1 γ) = I x x γ := by
  let K := chains X (ModuleCat.of ℝ ℝ)
  -- the integral as a function on chains
  let J : K.X 1 ⟶ ModuleCat.of ℝ V := Limits.Cofan.IsColimit.desc
    ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan _ 1)
    fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ V (I _ _ (simplexPath σ)))
  have hJ (σ) : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫ J =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ V (I _ _ (simplexPath σ))) :=
    Limits.Cofan.IsColimit.fac
      ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan _ 1) _ σ
  have hd : K.d 2 1 ≫ J = 0 := by
    refine SSet.chainComplex_hom_ext fun τ => ?_
    rw [← Category.assoc, ι_d_two, Preadditive.add_comp, Preadditive.sub_comp, hJ, hJ, hJ,
      hI.triangle]
    ext
    simp
  have hP (x : X) (γ : Path x x) :
      (K.homologyι 1 ≫ K.descOpcycles J 2 (by simp) hd).hom (loopH1 γ) = I x x γ := by
    refine (congrArg (K.descOpcycles J 2 (by simp) hd).hom (homologyι_loopH1 γ)).trans ?_
    rw [pathClass, simplexClass, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Category.assoc,
      K.p_descOpcycles, hJ]
    exact (one_smul ℝ _).trans (congr I _ _ (simplexPath_pathSimplex_apply γ))
  exact ⟨_, hP, fun P' hP' => sub_eq_zero.1 (eq_zero_of_loopH1_eq_zero fun x γ =>
    sub_eq_zero.2 ((hP' x γ).trans (hP x γ).symm))⟩

/-- The period map of a path integral: the linear map on first homology which sends the class of a
loop to the integral along it. -/
def periodMap (hI : IsPathIntegral I) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of X) →ₗ[ℝ] V :=
  hI.existsUnique_periodMap.choose

/-- The period map sends the class of a loop to the integral along it. -/
theorem periodMap_loopH1 (hI : IsPathIntegral I) {x : X} (γ : Path x x) :
    hI.periodMap (loopH1 γ) = I x x γ :=
  hI.existsUnique_periodMap.choose_spec.1 x γ

end IsPathIntegral

end ComplementaryLemmas
