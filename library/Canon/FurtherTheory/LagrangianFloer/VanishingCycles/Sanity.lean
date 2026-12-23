/-
Examples of vanishing cycles.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingCycles
import Canon.Lemmas.FurtherTheory.LagrangianFloer.NearbyStalk
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PowerClass
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SquareRootCover
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedCycles
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingRegular
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingTriangle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeTransport
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Examples of vanishing cycles

* The cover lives over the points where the function does not vanish (`range_expProjection`); that
  of the punctured plane is simply connected (`simplyConnectedSpace_expCover`), and the coordinate
  of the plane has no vanishing cycles (`isZero_stalk_coordinate`).
* The vanishing cycles complete the comparison with the nearby cycles to a distinguished triangle
  (`exists_distinguished_triangle`), and give a functor of derived categories
  (`exists_derived_functor`).
* The functor to the complexes on a subset of the zero fibre is the restriction of that to the
  complexes on the zero fibre (`nonempty_restriction_iso`).
* The vanishing cycles of the zero function are the shifted coefficients
  (`nonempty_iso_of_eq_zero`).
* The local system of a trivial double cover is the constant sheaf (`nonempty_localSystem_iso`);
  that of a connected double cover has no sections (`oddFunctions_eq_bot`,
  `localSystem_of_connected`).
* The vanishing cycles are supported on the critical points (`isZero_stalk_of_regular`).
* Along the critical set of a sum of `m` squares they have rank one in degree `m - 1`
  (`stalk_of_squares`), and no other stalk on the zero fibre (`stalk_sumSquares`): a Morse point in
  every dimension and the clean critical sets.  The nearby cycles have the cohomology of a sphere
  there (`nearbyStalk_of_squares`).
* The Milnor number of `z ^ n` is `n - 1` (`stalk_pow`).
* For square roots of a function they are the vanishing cycles of the other definition of the
  library (`nonempty_iso_twistedVanishingCycles`).
-/

noncomputable section

namespace FurtherTheory.LagrangianFloer.VanishingCyclesTest

open CategoryTheory Limits TopologicalSpace Opposite Pretriangulated
open StatementNotions.WebsterWilliamson (coneMapIso)
open scoped Manifold ContDiff

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section General

variable (k : Type) [CommRing k] {U Q : Type} [TopologicalSpace U] (f : C(U, ℂ))
  [TopologicalSpace Q] {p : Q → U} (hp : IsDoubleCovering p) {X : Set U} (hX : X ⊆ f ⁻¹' {0})
  (C : SheafComplex k (TopCat.of U))

/-- The function has logarithms exactly at the points where it does not vanish. -/
theorem range_expProjection {U : TopCat.{0}} (f : U → ℂ) :
    Set.range (expProjection f) = {u | f u ≠ 0} := by
  refine Set.Subset.antisymm ?_ fun u hu => ⟨⟨(u, Complex.log (f u)), Complex.exp_log hu⟩, rfl⟩
  rintro _ ⟨p, rfl⟩ h
  exact Complex.exp_ne_zero _ (p.2.trans h)

/-- For the identity of `ℂ` the cover is the universal cover of the punctured plane. -/
theorem simplyConnectedSpace_expCover :
    SimplyConnectedSpace (expCover (U := TopCat.of ℂ) fun z => z) := by
  let e : expCover (U := TopCat.of ℂ) (fun z => z) ≃ₜ ℂ := {
    toFun p := p.1.2
    invFun w := ⟨(Complex.exp w, w), rfl⟩
    left_inv p := Subtype.ext (Prod.ext p.2 rfl)
    right_inv _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- The constant sheaf, as a complex in degree zero. -/
abbrev constantComplex (U : TopCat.{0}) : SheafComplex k U :=
  (CochainComplex.singleFunctor _ 0).obj
    ((constantSheaf (Opens.grothendieckTopology U) (ModuleCat.{0} k)).obj (ModuleCat.of k k))

/-- The restriction to the set of zeros, as an object of the derived category. -/
abbrev onZeros (X : Set U) (C : SheafComplex k (TopCat.of U)) :
    DerivedCategory ((TopCat.of X).Sheaf (ModuleCat.{0} k)) :=
  DerivedCategory.Q.obj ((inverseImageFunctor k
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of X ⟶ TopCat.of U)).obj C)

/-- **The distinguished triangle** of the comparison with the nearby cycles, for every K-injective
resolution of the coefficients on the cover. -/
theorem exists_distinguished_triangle {I : SheafComplex k (expCover (U := TopCat.of U) f)}
    [I.IsKInjective] (r : (inverseImageFunctor k (expProjection (U := TopCat.of U) f)).obj C ⟶ I)
    [QuasiIso r] :
    ∃ (a : onZeros k X ((directImageFunctor k (expProjection (U := TopCat.of U) f)).obj I) ⟶
        DerivedCategory.Q.obj (vanishingCycles k f C hX))
      (b : DerivedCategory.Q.obj (vanishingCycles k f C hX) ⟶ (onZeros k X C)⟦(1 : ℤ)⟧),
      Triangle.mk (DerivedCategory.Q.map ((inverseImageFunctor k (subsetIncl X)).map
        ((imageAdjunction k (expProjection (U := TopCat.of U) f)).homEquiv _ _ r))) a b ∈
          distTriang _ :=
  exists_vanishing_triangle (U := TopCat.of U) f (subsetIncl X) r

/-- The vanishing cycle functor, to the complexes on a subset of the zero fibre. -/
abbrev cycleFunctor : SheafComplex k (TopCat.of U) ⥤ SheafComplex k (TopCat.of X) :=
  Functor.comp (vanishingCycles k f)
    (Pi.eval (fun Y : {Y // Y ⊆ f ⁻¹' {0}} => SheafComplex k (TopCat.of Y.1)) ⟨X, hX⟩)

/-- **The functor of derived categories**: the vanishing cycles respect quasi-isomorphisms. -/
theorem exists_derived_functor :
    ∃ Φ : DerivedCategory ((TopCat.of U).Sheaf (ModuleCat.{0} k)) ⥤
        DerivedCategory ((TopCat.of X).Sheaf (ModuleCat.{0} k)),
      Nonempty (DerivedCategory.Q ⋙ Φ ≅ cycleFunctor k f hX ⋙ DerivedCategory.Q) :=
  exists_vanishing_functor (U := TopCat.of U) f (subsetIncl X)

/-- **The vanishing cycles of the zero function** are the shifted coefficients. -/
theorem nonempty_iso_of_eq_zero (hf : ∀ u, f u = 0) :
    Nonempty (DerivedCategory.Q.obj (vanishingCycles k f C hX) ≅ (onZeros k X C)⟦(1 : ℤ)⟧) :=
  nonempty_vanishingIso_of_eq_zero (U := TopCat.of U) f (subsetIncl X) hf C

/-- **The zero fibre** is where the vanishing cycles live: the functor to the complexes on a subset
is the one to the complexes on the zero fibre, followed by the restriction. -/
theorem nonempty_restriction_iso :
    Nonempty (cycleFunctor k f subset_rfl ⋙ inverseImageFunctor k
      (TopCat.ofHom ⟨Set.inclusion hX, continuous_inclusion hX⟩) ≅ cycleFunctor k f hX) := by
  let i := subsetIncl (f ⁻¹' {0})
  let j : TopCat.of X ⟶ TopCat.of (f ⁻¹' {0}) :=
    TopCat.ofHom ⟨Set.inclusion hX, continuous_inclusion hX⟩
  let θ : inverseImageFunctor k i ⋙ inverseImageFunctor k j ≅ inverseImageFunctor k (j ≫ i) :=
    NatIso.mapHomologicalComplex (sheafPullbackComp k j i) _
  exact ⟨coneMapIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)
    (toNearbyCycles k (U := TopCat.of U) f i) ≪≫ WebsterWilliamson.coneFunctorIso
      (φ' := toNearbyCycles k (U := TopCat.of U) f (j ≫ i)) θ
      (Functor.isoWhiskerLeft (coverDirectImage k (U := TopCat.of U) f) θ)
      fun _ => θ.hom.naturality _⟩

variable {k f}

/-- The local system of a double cover with a section is the constant sheaf. -/
theorem nonempty_localSystem_iso {s : C(U, Q)} (hs : ∀ x, p (s x) = x) :
    Nonempty (localSystem k hp ≅ constantComplex k (TopCat.of U)) :=
  ⟨(trivialLocalSystemIso k hp hs).symm⟩

/-- The local system of a connected double cover has no sections, if two is not a zero divisor. -/
theorem oddFunctions_eq_bot [PreconnectedSpace Q] (h2 : ∀ c : k, c = -c → c = 0) :
    oddFunctions k hp Set.univ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun s hs => funext fun y => h2 _ ?_
  have : PreconnectedSpace (p ⁻¹' Set.univ) := by
    rw [Set.preimage_univ]
    exact Subtype.preconnectedSpace isPreconnected_univ
  exact (hs.1.apply_eq_of_preconnectedSpace y ⟨hp.sheetSwap y, trivial⟩).trans
    (hs.2 y.1 trivial trivial)

/-- **The local system of a connected double cover** has no section but zero, if two is not a zero
divisor.
The vanishing cycles of the zero function with these coefficients are this local system, shifted. -/
theorem localSystem_of_connected [PreconnectedSpace Q] (h2 : ∀ c : k, c = -c → c = 0)
    (hf : ∀ u, f u = 0) :
    oddFunctions k hp Set.univ = ⊥ ∧
      Nonempty (DerivedCategory.Q.obj (vanishingCycles k f (localSystem k hp) hX) ≅
        (onZeros k X (localSystem k hp))⟦(1 : ℤ)⟧) :=
  ⟨oddFunctions_eq_bot hp h2, nonempty_iso_of_eq_zero k f hX _ hf⟩

end General

section Stalk

variable {k : Type} [CommRing k] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U Q : Type} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ω U]
  {f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯} [TopologicalSpace Q] {p : Q → U} (hp : IsDoubleCovering p)
  {X : Set U} (hX : X ⊆ f ⁻¹' {0})

/-- The stalks of the cohomology of a complex of sheaves. -/
def stalkHomologyIso {P : TopCat.{0}} (K : SheafComplex k P) (x : P) (j : ℤ) :
    (K.homology j).presheaf.stalk x ≅ ((stalkFunctor k x).obj K).homology j :=
  ((K.sc j).mapHomologyIso (TopCat.Sheaf.Microlocal.moduleStalk k x)).symm

/-- The stalks of the vanishing cycles of the constant sheaf are those of a trivial double cover. -/
def constantStalkIso (x : X) (j : ℤ) :
    ((vanishingCycles k f (constantComplex k (TopCat.of U)) hX).homology j).presheaf.stalk x ≅
      ((vanishingCycles k f (localSystem k (isDoubleCovering_fst U)) hX).homology
        j).presheaf.stalk x :=
  (TopCat.Sheaf.forget _ _ ⋙ TopCat.Presheaf.stalkFunctor (X := TopCat.of X) _ x).mapIso
    ((vanishingCycleFunctor k (U := TopCat.of U) f (subsetIncl X) ⋙
      HomologicalComplex.homologyFunctor _ _ j).mapIso (trivialLocalSystemIso k
        (isDoubleCovering_fst U) (s := ⟨fun u => (u, true), by fun_prop⟩) fun _ => rfl))

variable (k f) in
/-- The stalks, on the zero fibre, of the cohomology of the vanishing cycles of the constant sheaf. -/
abbrev vanishingStalk (x : f ⁻¹' {0}) (j : ℤ) : ModuleCat.{0} k :=
  ((vanishingCycles k f (constantComplex k (TopCat.of U)) subset_rfl).homology j).presheaf.stalk x

variable [MetrizableSpace U]

/-- **The vanishing cycles are supported on the critical points**, with coefficients in the local
system of a double cover. -/
theorem isZero_stalk_of_regular [CompleteSpace E] (x : X) (hx : mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f x ≠ 0)
    (j : ℤ) :
    IsZero (((vanishingCycles k f (localSystem k hp) hX).homology j).presheaf.stalk x) :=
  (isZero_stalk_of_mfderiv_ne_zero hp hX x hx j).of_iso
    (stalkHomologyIso (P := TopCat.of X) (vanishingCycles k f (localSystem k hp) hX) x j)

/-- **Morse points and clean critical sets**: where the function is a sum of `m` squares in some
coordinates, the vanishing cycles of the local system of a double cover have rank one, in degree
`m - 1`. -/
theorem stalk_of_squares {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {y₀ : Y} {m : ℕ}
    {e : OpenPartialHomeomorph (Y × (Fin m → ℂ)) U} (h₀ : (y₀, (0 : Fin m → ℂ)) ∈ e.source)
    (he : ∀ p ∈ e.source, f (e p) = ∑ i, p.2 i ^ 2) (x : X) (hx : e (y₀, 0) = x) :
    Nonempty (((vanishingCycles k f (localSystem k hp) hX).homology
        ((m : ℤ) - 1)).presheaf.stalk x ≃ₗ[k] k) ∧
      ∀ j ≠ (m : ℤ) - 1, IsZero (((vanishingCycles k f (localSystem k hp) hX).homology
        j).presheaf.stalk x) := by
  obtain ⟨⟨a⟩, ha⟩ := stalk_vanishingCycles (k := k) hp hX h₀ he x hx
  let e j := stalkHomologyIso (P := TopCat.of X) (vanishingCycles k f (localSystem k hp) hX) x j
  exact ⟨⟨(e _).toLinearEquiv.trans a⟩, fun j hj => (ha j hj).of_iso (e j)⟩

variable (k f X) in
/-- The stalks of the cohomology of the nearby cycles of the local system. -/
abbrev nearbyStalk (x : X) (j : ℤ) : ModuleCat.{0} k :=
  (((nearbyCycles k (U := TopCat.of U) f (subsetIncl X)).obj
    (localSystem k hp)).homology j).presheaf.stalk x

omit [IsManifold 𝓘(ℂ, E) ω U] in
/-- **The nearby cycles of a sum of `m > 1` squares** have the cohomology of the sphere in the
nearby fibre: rank one in the degrees zero and `m - 1`. -/
theorem nearbyStalk_of_squares {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {y₀ : Y} {m : ℕ}
    (hm : 1 < m) {e : OpenPartialHomeomorph (Y × (Fin m → ℂ)) U}
    (h₀ : (y₀, (0 : Fin m → ℂ)) ∈ e.source) (he : ∀ p ∈ e.source, f (e p) = ∑ i, p.2 i ^ 2) (x : X)
    (hx : e (y₀, 0) = x) (j : ℤ) :
    (j = 0 ∨ j = (m : ℤ) - 1 → Nonempty (nearbyStalk k f hp X x j ≃ₗ[k] k)) ∧
      (j ≠ 0 → j ≠ (m : ℤ) - 1 → IsZero (nearbyStalk k f hp X x j)) := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  let a := stalkHomologyIso (P := TopCat.of X) ((nearbyCycles k (U := TopCat.of U) f
    (subsetIncl X)).obj (localSystem k hp)) x j
  have h := homology_stalk_nearbyCycles (k := k) hp (subsetIncl X) x f.contMDiff.continuous
    (fun x => ⟨chartAt E x, mem_chart_source E x⟩) hm h₀ he hx j
  exact ⟨fun hj => (h.1 hj).map a.toLinearEquiv.trans, fun h₀ hj => (h.2 h₀ hj).of_iso a⟩

end Stalk

/-- **The cover is the universal one**: that of the punctured plane is simply connected.  So the
coordinate of the plane has no vanishing cycles at the origin, where it has no critical point. -/
theorem isZero_stalk_coordinate (k : Type) [CommRing k]
    (x : (ContMDiffMap.id : C^ω⟮𝓘(ℂ), ℂ; 𝓘(ℂ), ℂ⟯) ⁻¹' {0}) (j : ℤ) :
    SimplyConnectedSpace (expCover (U := TopCat.of ℂ) fun z => z) ∧
      IsZero (vanishingStalk k ContMDiffMap.id x j) := by
  refine ⟨simplyConnectedSpace_expCover, (isZero_stalk_of_regular (isDoubleCovering_fst ℂ)
    subset_rfl _ (fun h => one_ne_zero (α := ℂ) ?_) j).of_iso (constantStalkIso subset_rfl _ j)⟩
  exact congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) ((mfderiv_id (I := 𝓘(ℂ)) (x := x.1)).symm.trans h)

/-- The sum of the squares of the last `m` coordinates, as a holomorphic function. -/
def sumSquares (l m : ℕ) :
    C^ω⟮𝓘(ℂ, (Fin l → ℂ) × (Fin m → ℂ)), (Fin l → ℂ) × (Fin m → ℂ); 𝓘(ℂ), ℂ⟯ :=
  ⟨fun u => ∑ i, u.2 i ^ 2, ContDiff.contMDiff (by fun_prop)⟩

/-- The sum of squares has no critical point where one of the last `m` coordinates is not zero. -/
theorem mfderiv_sumSquares_ne_zero {l m : ℕ} {u : (Fin l → ℂ) × (Fin m → ℂ)} (hu : u.2 ≠ 0) :
    mfderiv 𝓘(ℂ, (Fin l → ℂ) × (Fin m → ℂ)) 𝓘(ℂ) (sumSquares l m) u ≠ 0 := by
  intro h
  have h₁ : HasFDerivAt (fun v : (Fin l → ℂ) × (Fin m → ℂ) => ∑ i, v.2 i ^ 2) _ u :=
    HasFDerivAt.fun_sum fun i _ => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).comp
      (.snd ℂ (Fin l → ℂ) _)).hasFDerivAt.pow 2
  refine hu (funext fun i => ?_)
  have h₂ : _ = (0 : ℂ) := congrArg (fun L : _ →L[ℂ] ℂ => L (0, Pi.single i 1))
    (h₁.fderiv.symm.trans (mfderiv_eq_fderiv.symm.trans h))
  simpa [Pi.single_apply] using h₂

/-- **The sum of `m` squares**, on its zero fibre: at the critical points the vanishing cycles have
rank one in degree `m - 1`, that of the sphere in the nearby fibre, and they have no other stalk. -/
theorem stalk_sumSquares (k : Type) [CommRing k] (l m : ℕ) (x : sumSquares l m ⁻¹' {0}) (j : ℤ) :
    (x.1.2 = 0 ∧ j = m - 1 → Nonempty (vanishingStalk k (sumSquares l m) x j ≃ₗ[k] k)) ∧
      (x.1.2 ≠ 0 ∨ j ≠ m - 1 → IsZero (vanishingStalk k (sumSquares l m) x j)) := by
  let e := constantStalkIso (k := k) (f := sumSquares l m) subset_rfl x j
  by_cases hx : x.1.2 = 0
  · obtain ⟨⟨a⟩, ha⟩ := stalk_of_squares (k := k) (isDoubleCovering_fst _) (f := sumSquares l m)
      subset_rfl (e := .refl _) trivial (fun _ _ => rfl) x (Prod.ext rfl hx.symm)
    refine ⟨fun h => ?_, fun h => (ha j (h.resolve_left (not_not.2 hx))).of_iso e⟩
    obtain rfl := h.2
    exact ⟨e.toLinearEquiv.trans a⟩
  · exact ⟨fun h => absurd h.1 hx, fun _ => (isZero_stalk_of_regular (isDoubleCovering_fst _)
      subset_rfl x (mfderiv_sumSquares_ne_zero hx) j).of_iso e⟩

/-- **The Milnor number of `z ^ n`**: its vanishing cycles in degree zero have rank `n - 1`. -/
theorem stalk_pow (k : Type) [CommRing k] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {n : ℕ} (hn : n ≠ 0) {f : C^ω⟮𝓘(ℂ, ℂ × V), ℂ × V; 𝓘(ℂ), ℂ⟯} (hf : ∀ z, f z = z.1 ^ n)
    (x : f ⁻¹' {0}) : Nonempty (vanishingStalk k f x 0 ≃ₗ[k] (Fin (n - 1) → k)) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn⟩
  let ψ : (ℂ → k) →ₗ[k] Fin (n - 1) → k :=
    LinearMap.funLeft k k (fun i => ζ ^ (i.1 + 1)) - LinearMap.funLeft k k fun _ => 1
  have hi : Function.Injective fun i : Fin (n - 1) => ζ ^ (i.1 + 1) := fun i j h =>
    Fin.ext (Nat.succ_injective (hζ.pow_inj (by omega) (by omega) h))
  have hψ : Function.Surjective ψ := fun a => by
    have h1 : ¬ ∃ i : Fin (n - 1), ζ ^ (i.1 + 1) = 1 := fun ⟨i, h⟩ =>
      hζ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero _) (by omega) h
    refine ⟨Function.extend (fun i : Fin (n - 1) => ζ ^ (i.1 + 1)) a fun _ => 0, funext fun i => ?_⟩
    simp [ψ, LinearMap.funLeft_apply, hi.extend_apply, Function.extend_apply' _ _ _ h1]
  have hx : (subsetIncl (f ⁻¹' {0}) x).1 = 0 := eq_zero_of_pow_eq_zero ((hf _).symm.trans x.2)
  let φ := powerClass hn hf k (subsetIncl (f ⁻¹' {0})) x
  have hk : LinearMap.ker φ = LinearMap.ker ψ := by
    ext g
    refine (powerClass_eq_zero_iff hn hf hx g).trans ⟨fun ⟨r, hr⟩ => funext fun i => ?_, fun h =>
      ⟨g 1, fun w hw => ?_⟩⟩
    · have hi : (ζ ^ (i.1 + 1)) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      exact sub_eq_zero.2 ((hr _ hi).trans (hr 1 (one_pow _)).symm)
    · have : NeZero n := ⟨hn⟩
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hw
      obtain rfl | i := i
      · rw [pow_zero]
      · exact sub_eq_zero.1 (congrFun h ⟨i, by omega⟩)
  let e := constantStalkIso (k := k) subset_rfl x 0 ≪≫ stalkHomologyIso (P := TopCat.of (f ⁻¹' {0}))
    (vanishingCycles k f (localSystem k (isDoubleCovering_fst _)) subset_rfl) x 0
  exact ⟨e.toLinearEquiv.trans
    ((φ.quotKerEquivOfSurjective (surjective_powerClass hn hf hx)).symm.trans
      ((Submodule.quotEquivOfEq _ _ hk).trans (ψ.quotKerEquivOfSurjective hψ)))⟩

/-- **Double covers of square roots**: if a double cover has a square root of a nowhere vanishing
function `φ` that changes its sign with the sheet, its vanishing cycles are those twisted by the
square roots of `φ`, for the other definition of the library. -/
theorem nonempty_iso_twistedVanishingCycles (k : Type) [Field k] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Type} [TopologicalSpace U] [MetrizableSpace U] [ChartedSpace E U]
    [IsManifold 𝓘(ℂ, E) ω U] (f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯) {Q : Type} [TopologicalSpace Q]
    {p : Q → U} (hp : IsDoubleCovering p) {X : Set U} (hX : ∀ x ∈ X, f x = 0) {φ : U → ℂ}
    (hφ : Continuous φ) (h0 : ∀ u, φ u ≠ 0) {s : Q → ℂ} (hs : Continuous s)
    (hsq : ∀ y, s y ^ 2 = φ (p y)) (hneg : ∀ y, s (hp.sheetSwap y) = -s y) (n : ℕ) :
    Nonempty (DerivedCategory.Q.obj (FarTopology.SkeinFloer.twistedVanishingCycles k
        (U := TopCat.of U) f φ (subsetIncl X) n) ≅
      DerivedCategory.Q.obj ((vanishingCycles k f (localSystem k hp) hX)⟦(n : ℤ) - 1⟧)) := by
  obtain ⟨u, hu, hτ⟩ := exists_isIso_sqrtCover hp hφ h0 hs hsq hneg
  exact ⟨twistedCyclesIso hX u hτ n⟩

end FurtherTheory.LagrangianFloer.VanishingCyclesTest

end
