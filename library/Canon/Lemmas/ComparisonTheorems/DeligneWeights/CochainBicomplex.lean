/-
The singular cochains and the constants on an open subspace, by double complexes.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.Edges
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.ExactSections
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.SectionComplex
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.SingularResolution

/-!
# The singular cochains and the constants on a subspace

Let `j : T ⟶ S` be a map of spaces.  The global sections over `S` of the canonical resolutions of
the singular cochains of the open subsets of `T` are a double complex.  When the open subsets of `T`
are paracompact, it has the cohomology of the sections of the cochains themselves; when `T` has a
basis of contractible open sets, it has that of the resolution of the constants.

## Main definitions

* `ComparisonTheorems.DeligneWeights.cochainBicomplex j a`: this double complex, for the term `a` of the
  canonical resolutions on `S`.

## Main results

* `ComparisonTheorems.DeligneWeights.isQuasiIsoOn_cochains`
* `ComparisonTheorems.DeligneWeights.isQuasiIsoOn_constants`
-/

open AlgebraicTopology CategoryTheory Opposite FurtherNotions FurtherNotions.Godement
  FurtherNotions.CompactifiedHypercovering FurtherNotions.WeightFiltration TopCat TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ComparisonTheorems.DeligneWeights

variable {S T : TopCat.{0}} (j : T ⟶ S) (a : ℕ)

section

variable {A B C : Coefficients T}

/-- The map that a map of presheaves on `T` gives on the global sections of the canonical resolution
of the direct images. -/
def pushSections (f : A ⟶ B) :
    ((power (a + 1)).obj ((Presheaf.pushforward _ j).obj A)).obj (op ⊤) →ₗ[ℚ]
      ((power (a + 1)).obj ((Presheaf.pushforward _ j).obj B)).obj (op ⊤) :=
  (((power (a + 1)).map ((Presheaf.pushforward _ j).map f)).app (op ⊤)).hom

variable {j a} {f : A ⟶ B} {g : B ⟶ C}

/-- A composition of maps of presheaves gives the composition of the maps on sections. -/
theorem pushSections_comp (f : A ⟶ B) (g : B ⟶ C) (s) :
    pushSections j a (f ≫ g) s = pushSections j a g (pushSections j a f s) := by
  simp only [pushSections, Functor.map_comp]
  rfl

/-- The zero map of presheaves gives the zero map on sections. -/
theorem pushSections_zero (s) : pushSections j a (0 : A ⟶ B) s = 0 := by
  simp only [pushSections, Functor.map_zero]
  rfl

/-- A pair of maps that is exact on the sections over all open subsets of `T` is exact on the
sections of the resolutions of the direct images. -/
theorem exact_pushSections
    (h : ∀ V : Opens T, Function.Exact (f.app (op V)).hom (g.app (op V)).hom) :
    Function.Exact (pushSections j a f) (pushSections j a g) :=
  exact_power_pushforward j h a ⊤

end

/-- The coboundary of the singular cochains of the open subsets of `T`. -/
def cochainD (T : TopCat.{0}) (q : ℕ) :
    onOpens (singularCochains q) T ⟶ onOpens (singularCochains (q + 1)) T :=
  Functor.whiskerLeft (Opens.toTopCat T).op (singularDifferential q)

/-- The coboundary of the singular cochains of the open subsets has square zero. -/
theorem cochainD_comp (T : TopCat.{0}) (q : ℕ) : cochainD T q ≫ cochainD T (q + 1) = 0 :=
  congrArg (Functor.whiskerLeft (Opens.toTopCat T).op) (singularDifferential_comp q)

/-- The **double complex** of the global sections over `S` of the canonical resolutions of the
singular cochains of the open subsets of `T`. -/
def cochainBicomplex : DoubleComplex ℚ where
  X q b := ((power (a + 1)).obj ((Presheaf.pushforward _ j).obj
    ((power (b + 1)).obj (onOpens (singularCochains q) T)))).obj (op ⊤)
  d q b := pushSections j a ((differential (b + 1)).app (onOpens (singularCochains q) T))
  δ q b := pushSections j a ((power (b + 1)).map (cochainD T q))
  d_d q b x := by
    rw [← pushSections_comp, differential_comp, pushSections_zero]
  δ_δ q b x := by
    rw [← pushSections_comp, ← Functor.map_comp, cochainD_comp, Functor.map_zero, pushSections_zero]
  δ_d q b x := by
    rw [← pushSections_comp, ← pushSections_comp, (differential (b + 1)).naturality]

/-! ### The columns -/

section

variable {j a}

/-- The terms of the resolution of the singular cochains are exact on sections. -/
theorem exact_differential [T2Space T] (hT : ∀ V : Opens T, ParacompactSpace V) (q n : ℕ)
    (V : Opens T) :
    Function.Exact (((differential n).app (onOpens (singularCochains q) T)).app (op V)).hom
      (((differential (n + 1)).app (onOpens (singularCochains q) T)).app (op V)).hom :=
  fun s => ⟨exists_powerD_cochainPresheaf_eq hT s, fun ⟨t, ht⟩ =>
    ht ▸ powerD_powerD (F := onOpens (singularCochains q) T) t⟩

/-- A section of the cochains, as a section of their resolution. -/
def cochainGerms (T : TopCat.{0}) (q : ℕ) :
    onOpens (singularCochains q) T ⟶ (power 1).obj (onOpens (singularCochains q) T) :=
  (differential 0).app (onOpens (singularCochains q) T)

variable (j a) in
/-- The sections of the cochains themselves, as elements of the first row of the double complex. -/
def cochainRow : (∀ q, ((power (a + 1)).obj ((Presheaf.pushforward _ j).obj
    (onOpens (singularCochains q) T))).obj (op ⊤)) →ₗ[ℚ] (cochainBicomplex j a).Total :=
  firstRow (cochainBicomplex j a) ∘ₗ LinearMap.piMap fun q => pushSections j a (cochainGerms T q)

/-- The differential of the columns vanishes on the sections of the cochains. -/
theorem d_cochainGerms (q : ℕ) (x) :
    (cochainBicomplex j a).d q 0 (pushSections j a (cochainGerms T q) x) = 0 :=
  (pushSections_comp _ _ _).symm.trans ((congrArg (fun f => pushSections j a f x)
    (differential_comp 0 _)).trans (pushSections_zero x))

/-- The inclusion of the sections of the cochains commutes with their coboundaries. -/
theorem δ_cochainGerms (q : ℕ) (x) :
    (cochainBicomplex j a).δ q 0 (pushSections j a (cochainGerms T q) x) =
      pushSections j a (cochainGerms T (q + 1)) (pushSections j a (cochainD T q) x) :=
  (pushSections_comp _ _ _).symm.trans ((congrArg (fun f => pushSections j a f x)
    ((differential 0).naturality (cochainD T q)).symm).trans (pushSections_comp _ _ _))

/-- The inclusion of the sections of the cochains in the double complex is a map of complexes. -/
theorem totalD_cochainRow (x) :
    cochainRow j a (sequenceD (fun q => pushSections j a (cochainD T q)) x) =
      (cochainBicomplex j a).totalD (cochainRow j a x) :=
  totalD_columns d_cochainGerms δ_cochainGerms x

/-- **The resolutions of the singular cochains**: the double complex has the cohomology of the
sections of the cochains themselves. -/
theorem isQuasiIsoOn_cochains [T2Space T] (hT : ∀ V : Opens T, ParacompactSpace V) :
    IsQuasiIsoOn (k := ℚ) (sequenceD fun q => pushSections j a (cochainD T q))
      (cochainBicomplex j a).totalD (cochainRow j a) ⊤ ⊤ := by
  refine isQuasiIsoOn_columns _ (fun q x => ?_) d_cochainGerms δ_cochainGerms (fun q x hx => ?_)
    (fun q b x hx => ?_) (fun x hx hx' => ?_) fun q x hx hx' => ?_
  · rw [← pushSections_comp, cochainD_comp, pushSections_zero]
  · exact (exact_pushSections (exact_differential hT q 0) x).1 hx
  · exact (exact_pushSections (exact_differential hT q (b + 1)) x).1 hx
  · have h (V : Opens T) : ExactOn (𝟙 (onOpens (singularCochains 0) T)) 0 (cochainGerms T 0)
        (cochainD T 0) V := fun s hs hs' =>
      ⟨0, rfl, (eq_zero_of_powerD_eq_zero hs' hs).symm⟩
    obtain ⟨t, -, ht⟩ := ExactOn.power_pushforward h j (a + 1) ⊤ x hx' hx
    exact ht.symm.trans (pushSections_zero t)
  · have h (V : Opens T) : ExactOn (cochainGerms T q) (cochainD T q) (cochainGerms T (q + 1))
        (cochainD T (q + 1)) V := fun s hs hs' => exists_singularCoboundary_eq hs' hs
    exact ExactOn.power_pushforward h j (a + 1) ⊤ x hx' hx

end

/-! ### The rows -/

/-- The constants as cochains of degree zero of the open subsets of `T`. -/
def cochainConstants (T : TopCat.{0}) : onOpens rationals T ⟶ onOpens (singularCochains 0) T :=
  Functor.whiskerLeft (Opens.toTopCat T).op constants

/-- The constants are cocycles. -/
theorem cochainConstants_comp (T : TopCat.{0}) : cochainConstants T ≫ cochainD T 0 = 0 :=
  congrArg (Functor.whiskerLeft (Opens.toTopCat T).op) constants_comp

section

variable {j a} (hT : ∀ (x : T) (U : Opens T), x ∈ U → ∃ W ≤ U, x ∈ W ∧ ContractibleSpace W)

include hT

/-- **The lemma of Poincaré** in positive degrees: the singular cochains are exact on stalks when
`T` has a basis of contractible open sets. -/
theorem stalkExact_cochainD (q : ℕ) (V : Opens T) :
    StalkExact (cochainD T q) (cochainD T (q + 1)) V := by
  refine stalkExact_of_basis (cochainD_comp T q) fun x _ U hx => ?_
  obtain ⟨W, hW, hxW, h⟩ := hT x U hx
  exact ⟨W, hW, hxW, fun s hs => exists_singularCoboundary_eq_of_contractible hs⟩

/-- On stalks the cocycles of degree zero are the constants. -/
theorem stalkExact_cochainConstants (V : Opens T) :
    StalkExact (cochainConstants T) (cochainD T 0) V := by
  refine stalkExact_of_basis (cochainConstants_comp T) fun x _ U hx => ?_
  obtain ⟨W, hW, hxW, h⟩ := hT x U hx
  refine ⟨W, hW, hxW, fun s hs => ?_⟩
  obtain ⟨c, hc⟩ := exists_eq_const_of_contractible (W := W) hs
  exact ⟨c, hc.symm⟩

/-- On stalks the constants inject into the cochains of degree zero. -/
theorem stalkExact_zero_cochainConstants (V : Opens T) :
    StalkExact (0 : onOpens rationals T ⟶ onOpens rationals T) (cochainConstants T) V := by
  refine stalkExact_of_basis Limits.zero_comp fun x _ U hx => ?_
  obtain ⟨W, hW, hxW, h⟩ := hT x U hx
  exact ⟨W, hW, hxW, fun s hs => ⟨0, (congrFun hs (SingularSimplex.vertexAt ⟨x, hxW⟩)).symm⟩⟩

/-- **The singular cochains resolve the constants**: the double complex has the cohomology of the
resolution of the constants. -/
theorem isQuasiIsoOn_constants :
    IsQuasiIsoOn (k := ℚ)
      (sequenceD fun b => pushSections j a ((differential (b + 1)).app (onOpens rationals T)))
      (cochainBicomplex j a).totalD
      (LinearMap.single ℚ _ 0 ∘ₗ LinearMap.piMap fun b =>
        pushSections j a ((power (b + 1)).map (cochainConstants T))) ⊤ ⊤ := by
  refine isQuasiIsoOn_rows (B := cochainBicomplex j a) _ (fun b x => ?_) (fun b x => ?_)
    (fun b x => ?_) (fun b x hx => ?_) (fun b => ?_) fun q b x hx => ?_
  · rw [← pushSections_comp, differential_comp, pushSections_zero]
  · refine (pushSections_comp _ _ _).symm.trans ?_
    rw [← Functor.map_comp, cochainConstants_comp, Functor.map_zero, pushSections_zero]
  · exact (pushSections_comp _ _ _).symm.trans ((congrArg (fun f => pushSections j a f x)
      ((differential (b + 1)).naturality (cochainConstants T))).trans (pushSections_comp _ _ _))
  · exact (exact_pushSections (fun V => (stalkExact_cochainConstants hT V).sections b) x).1 hx
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨t, ht⟩ := (exact_pushSections (fun V =>
      (stalkExact_zero_cochainConstants hT V).sections b) x).1 hx
    rw [← ht, Functor.map_zero, pushSections_zero]
  · exact (exact_pushSections (fun V => (stalkExact_cochainD hT q V).sections b) x).1 hx

end

end ComparisonTheorems.DeligneWeights
