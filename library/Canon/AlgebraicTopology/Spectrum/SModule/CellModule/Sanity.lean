import Canon.AlgebraicTopology.Spectrum.SModule.CellModule
import Canon.Lemmas.StableHomotopy.BasedSetSphereModules
import Canon.Lemmas.CellRounds.FreeModule
import Canon.Lemmas.SphereCells.Cofiber

/-!
# Tests for cell R-modules

Over every smash structure and every S-algebra `R`:

* `isCellRModule_of_isInitial`: the initial module is a cell module, without cells.
* `isCellRModule_of_rounds`: finitely many rounds of cells give a cell module, in particular
  one cone on a sphere module of any dimension (`isCellRModule_of_isPushout`) and a second cone
  attached to the result (`isCellRModule_of_isPushout_of_isPushout`).
* `isCellRModule_coproduct`: wedges of cell modules are cell modules.
* `isCellRModule_freeRModule`: the free module on a cell spectrum is a cell module.
* `isCellRModule_sphere`: over an infinite-dimensional universe every sphere module `S_R^q`,
  `q ∈ ℤ`, is a cell module, with one cell, the cone of a sphere module `S_R^(q-1)`.
* `isCellRModule_cofiber_of_sphere`: so is the cofiber of every map `S_R^q → S_R^r`, with a cell at
  the second stage.

In `BasedSetModel.pointedSmash`, a smash structure over the universe `ℝ⁰`, a spectrum is a based
space and a module over the sphere is a based set. Nothing is stabilised there, but all modules and
their maps can be listed, which decides what is no cell module:

* `injective_sphereCell`: a sphere module lies in its cone.
* `isCellRModule_cofiber`: the cofiber of a sphere module in its cone is a cell module with one
  cell, and is not zero.
* `not_isCellRModule_selfRModule`: the sphere, as a module over itself, is not a cell module: every
  cell contributes a continuum of points, one for every interior parameter of its cone, and the
  sphere has one point besides the base point.
-/

noncomputable section

namespace CellModuleSanity

open CategoryTheory Limits HomotopicalAlgebra CoordinateFree unitInterval

section General

universe u v

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  (R : L.SAlgebra)

/-- The data of a cell: a dimension `q`, a sphere spectrum `S^q` and its cone. -/
abbrev CellDatum (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :=
  Σ q : ℤ, Σ S : IntSphereSpectrum.{u, v} (IndexingSet.univ : IndexingSet U) q,
    SmashWithSpace.{u, 0, v} S.spectrum (1 : I)

/-- An initial `R`-module is a cell `R`-module. -/
theorem isCellRModule_of_isInitial {X : R.Mod} (hX : IsInitial X) : R.IsCellRModule X := by
  refine ⟨X, hX, ⟨?_⟩⟩
  rw [hX.hom_ext (hX.to X) (𝟙 X)]
  exact CellRounds.refl _ hX X

/-- Cell `R`-modules are closed under isomorphisms. -/
theorem isCellRModule_of_iso {M N : R.Mod} (e : M ≅ N) (h : R.IsCellRModule M) :
    R.IsCellRModule N := by
  obtain ⟨X, hX, ⟨c⟩⟩ := h
  exact ⟨X, hX, ⟨CellRounds.ofArrowIso c (Arrow.isoMk (Iso.refl X) e (hX.hom_ext _ _))⟩⟩

/-- **Finitely many rounds.** A module obtained from an initial one in finitely many rounds, each of
which attaches a set of cones along a wedge of spheres, is a cell module. -/
theorem isCellRModule_of_rounds {X M : R.Mod} (hX : IsInitial X) {f : X ⟶ M}
    (hf : (CellRounds.rounds.{v} (L.sphereCell R)).multiplicativeClosure f) :
    R.IsCellRModule M := by
  obtain ⟨c⟩ := CellRounds.nonempty_of_multiplicativeClosure hX hf
  refine ⟨X, hX, ⟨?_⟩⟩
  rwa [hX.hom_ext (hX.to M) f]

/-- **One cell, in any dimension and over any `R`.** The cofiber of a sphere module `S_R^q` in
its cone, a pushout of the cone along a map to an initial module, is a cell module for every
`q : ℤ` and every choice of sphere spectrum and cone. -/
theorem isCellRModule_of_isPushout (a : CellDatum.{u, v} U) {X Y : R.Mod} (hX : IsInitial X)
    {g : L.freeRModule R a.2.1.spectrum ⟶ X} {i : X ⟶ Y} {c : L.freeRModule R a.2.2.spectrum ⟶ Y}
    (h : IsPushout g (L.sphereCell R a) i c) : R.IsCellRModule Y :=
  isCellRModule_of_rounds R hX (.of _ ⟨CellRounds.attachOne a h⟩)

/-- **A second stage.** A cone attached to a module with one cell, along any map from any sphere
module, gives a cell module. -/
theorem isCellRModule_of_isPushout_of_isPushout (a b : CellDatum.{u, v} U) {X Y Z : R.Mod}
    (hX : IsInitial X) {g : L.freeRModule R a.2.1.spectrum ⟶ X} {i : X ⟶ Y}
    {c : L.freeRModule R a.2.2.spectrum ⟶ Y} (h : IsPushout g (L.sphereCell R a) i c)
    {g' : L.freeRModule R b.2.1.spectrum ⟶ Y} {i' : Y ⟶ Z}
    {c' : L.freeRModule R b.2.2.spectrum ⟶ Z} (h' : IsPushout g' (L.sphereCell R b) i' c') :
    R.IsCellRModule Z :=
  isCellRModule_of_rounds R hX (f := i ≫ i') (.comp_of _ _ (.of _ ⟨CellRounds.attachOne a h⟩)
    ⟨CellRounds.attachOne b h'⟩)

/-- **Wedges** (EKMM, III.2.6(i)). A coproduct of cell modules is a cell module. -/
theorem isCellRModule_coproduct {ι : Type v} [HasCoproductsOfShape ι R.Mod] {M : ι → R.Mod}
    (h : ∀ i, R.IsCellRModule (M i)) {b : Cofan M} (hb : IsColimit b) : R.IsCellRModule b.pt := by
  choose X hX c using h
  have hI : IsInitial (∐ X) := IsInitial.ofUniqueHom
    (fun N => Limits.Sigma.desc fun i => (hX i).to N)
    fun N m => Limits.Sigma.hom_ext _ _ fun i => (hX i).hom_ext _ _
  refine ⟨∐ X, hI, ⟨?_⟩⟩
  rw [hI.hom_ext (hI.to b.pt) (Limits.Sigma.desc fun i => (hX i).to (M i) ≫ b.inj i)]
  exact CellRounds.coproduct (fun i => (c i).some) hb

/-- **Free modules.** The free `R`-module on a cell spectrum is a cell module. -/
theorem isCellRModule_freeRModule {Z E : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)}
    (hZ : IsZero Z) (h : Spectrum.IsCellAttachment (hZ.to_ E)) :
    R.IsCellRModule (L.freeRModule R E) :=
  CellRounds.isCellRModule_freeRModule R hZ h

/-- A choice of extension over every cell gives a map out of a cell complex which restricts on
every cell to the chosen extension of its restriction to the boundary. -/
theorem exists_cells_desc {C : Type*} [Category C] {ι : Type*} {A B : ι → C}
    {cell : ∀ a, A a ⟶ B a} {X Y T : C} {f : X ⟶ Y}
    (c : RelativeCellComplex (fun _ : ℕ => cell) f) (φ : X ⟶ T)
    (ext : ∀ a, (A a ⟶ T) → (B a ⟶ T)) (hext : ∀ a b, cell a ≫ ext a b = b) :
    ∃ ψ : Y ⟶ T, ∀ γ : c.Cells, ∃ b, γ.ι ≫ ψ = ext γ.i b := by
  let step (n : ℕ) (ψ : c.F.obj n ⟶ T) : c.F.obj (n + 1) ⟶ T :=
    (c.attachCells n (not_isMax n)).isPushout.desc ψ
      (Cofan.IsColimit.desc (c.attachCells n (not_isMax n)).isColimit₂ fun k =>
        ext _ ((c.attachCells n (not_isMax n)).cofan₁.inj k ≫
          (c.attachCells n (not_isMax n)).g₁ ≫ ψ))
      (Cofan.IsColimit.hom_ext (c.attachCells n (not_isMax n)).isColimit₁ _ _ fun k => by
        rw [AttachCells.hm_assoc, Cofan.IsColimit.fac]
        exact (hext _ _).symm)
  let ψ : ∀ n, c.F.obj n ⟶ T := fun n =>
    Nat.rec (c.isoBot.hom ≫ φ) (fun n ψ => step n ψ) n
  have hψ : ∀ n, c.F.map (homOfLE (Nat.le_add_right n 1)) ≫ ψ (n + 1) = ψ n :=
    fun n => (c.attachCells n (not_isMax n)).isPushout.inl_desc _ _ _
  let s : Cocone c.F := Cocone.mk T (NatTrans.ofSequence ψ fun n =>
    (hψ n).trans (Category.comp_id _).symm)
  refine ⟨c.isColimit.desc s, fun γ => ⟨(c.attachCells γ.j γ.hj).cofan₁.inj γ.k ≫
    (c.attachCells γ.j γ.hj).g₁ ≫ ψ γ.j, ?_⟩⟩
  have e₁ : c.incl.app (γ.j + 1) ≫ c.isColimit.desc s = ψ (γ.j + 1) :=
    c.isColimit.fac s (γ.j + 1)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) e₁).trans ((Category.assoc _ _ _).trans ?_)
  change _ ≫ _ ≫ step γ.j (ψ γ.j) = _
  exact (congrArg (_ ≫ ·) ((c.attachCells γ.j γ.hj).isPushout.inr_desc _ _ _)).trans
    (Cofan.IsColimit.fac _ _ _)

end General

section Spheres

universe u

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, u} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  (R : L.SAlgebra)

/-- Over an infinite-dimensional universe the sphere module `S_R^q` is obtained from an initial
module by attaching the cone of a sphere module. -/
theorem exists_isPushout_sphere (hU : ¬ FiniteDimensional ℝ U) {q : ℤ}
    (S : IntSphereSpectrum.{u, u} (IndexingSet.univ : IndexingSet U) q) :
    ∃ (a : CellDatum.{u, u} U) (X : R.Mod) (_ : IsInitial X)
      (g : L.freeRModule R a.2.1.spectrum ⟶ X) (i : X ⟶ L.freeRModule R S.spectrum)
      (c : L.freeRModule R a.2.2.spectrum ⟶ L.freeRModule R S.spectrum),
      a.1 + 1 = q ∧ IsPushout g (L.sphereCell R a) i c := by
  obtain ⟨Z, hZ⟩ := exists_isZero_spectrum (IndexingSet.univ : IndexingSet U)
  obtain ⟨a, c, ha, hc⟩ := CoordinateFree.exists_isPushout_sphere hU S hZ
  have : PreservesColimitsOfSize.{0, 0} (CellRounds.freeFunctor L R) :=
    CellRounds.preservesColimits_freeFunctor R
  exact ⟨a, _, hZ.isInitial.isInitialObj (CellRounds.freeFunctor L R), _, _, _, ha,
    hc.map (CellRounds.freeFunctor L R)⟩

/-- **Spheres.** Over an infinite-dimensional universe the sphere module `S_R^q` is a cell module,
for every `q : ℤ`. -/
theorem isCellRModule_sphere (hU : ¬ FiniteDimensional ℝ U) {q : ℤ}
    (S : IntSphereSpectrum.{u, u} (IndexingSet.univ : IndexingSet U) q) :
    R.IsCellRModule (L.freeRModule R S.spectrum) := by
  obtain ⟨a, X, hX, g, i, c, -, h⟩ := exists_isPushout_sphere R hU S
  exact isCellRModule_of_isPushout R a hX h

/-- **Cofibers of maps of spheres.** Over an infinite-dimensional universe the cofiber of any map
`S_R^q → S_R^r` is a cell module: the cone of `S_R^q` is attached at the second stage. -/
theorem isCellRModule_cofiber_of_sphere (hU : ¬ FiniteDimensional ℝ U) (a : CellDatum.{u, u} U)
    {r : ℤ} (S : IntSphereSpectrum.{u, u} (IndexingSet.univ : IndexingSet U) r)
    {φ : L.freeRModule R a.2.1.spectrum ⟶ L.freeRModule R S.spectrum} {M : R.Mod}
    {i : L.freeRModule R S.spectrum ⟶ M} {c : L.freeRModule R a.2.2.spectrum ⟶ M}
    (h : IsPushout φ (L.sphereCell R a) i c) : R.IsCellRModule M := by
  obtain ⟨b, X, hX, g, j, d, -, h'⟩ := exists_isPushout_sphere R hU S
  exact isCellRModule_of_isPushout_of_isPushout R b a hX h' h

end Spheres

open BasedSetModel

open scoped Classical

/-- The non-base point of the sphere. -/
def one : Pt sphere := ⟨some (), Option.some_ne_none _⟩

theorem pt_sphere_unique (a : Pt sphere) : a = one := by
  obtain ⟨_ | ⟨⟩, h⟩ := a
  · exact absurd rfl h
  · rfl

/-- The point of the free module on `X` over a non-base point of `X`. -/
def point (X : Spectrum.{0, 0} univR0) (m : Pt (indMonad.free.obj X)) :
    car (pointedSmash.freeRModule sphereAlgebra X).obj.carrier :=
  some (one, ⟨some (one, m), Option.some_ne_none _⟩)

theorem hom_free_ext {X : Spectrum.{0, 0} univR0} {N : sphereAlgebra.Mod}
    {a b : pointedSmash.freeRModule sphereAlgebra X ⟶ N}
    (h : ∀ m, fn a.hom.hom (point X m) = fn b.hom.hom (point X m)) : a = b := by
  refine ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext (hom_ext' fun x => ?_))
  rcases x with _ | ⟨s, ⟨_ | ⟨s', m⟩, hm⟩⟩
  · exact (fn_base a.hom.hom).trans (fn_base b.hom.hom).symm
  · exact absurd rfl hm
  · rw [pt_sphere_unique s]
    obtain rfl := pt_sphere_unique s'
    exact h m

/-- The map of modules `free X → S` of a map of spectra `X → S`. -/
def ofSpecHom {X : Spectrum.{0, 0} univR0} (f : X ⟶ sphere.A) :
    pointedSmash.freeRModule sphereAlgebra X ⟶ sphereModule :=
  ObjectProperty.homMk ⟨(pointedSmash.smash.obj sphere).map (unitMapApp (indMonad.free.obj X) ≫
      toMk (indMonad.free.obj X) (fun x => f.hom.map V0 x) (f.hom.map_base V0)) ≫
        unitMapApp sphere,
    pointedSmash.map_comp_mul_isLinear sphereAlgebra _⟩

theorem ofSpecHom_point {X : Spectrum.{0, 0} univR0} (f : X ⟶ sphere.A)
    (m : Pt (indMonad.free.obj X)) : fn (ofSpecHom f).hom.hom (point X m) = f.hom.map V0 m.1 := by
  change toCar ((pair (fo (𝟙 sphere) one) (fo (unitMapApp (indMonad.free.obj X) ≫
    toMk (indMonad.free.obj X) (fun x => f.hom.map V0 x) (f.hom.map_base V0))
      ⟨some (one, m), Option.some_ne_none _⟩)).map Prod.snd) = _
  rw [fo_id, fo_eq, fn_comp]
  change toCar ((pair (some one) (ofCar (f.hom.map V0 m.1))).map Prod.snd) = _
  cases h : ofCar (M := sphere) (f.hom.map V0 m.1) <;>
    exact (congrArg toCar h).symm.trans (toCar_ofCar (M := sphere) _)

/-- A map of spectra acts on the points of free modules by itself. -/
theorem freeRModuleMap_point {X Y : Spectrum.{0, 0} univR0} (h : X ⟶ Y)
    (m : Pt (indMonad.free.obj X)) :
    fn (pointedSmash.freeRModuleMap sphereAlgebra h).hom.hom (point X m) =
      (ofCar (M := indMonad.free.obj Y) (h.hom.map V0 m.1)).elim none (point Y) := by
  change fn (smMap (𝟙 sphere) (smMap (𝟙 sphere) (indMonad.free.map h)))
    (some (one, (⟨some (one, m), Option.some_ne_none _⟩ :
      Pt (smObj sphere (indMonad.free.obj X))))) = _
  rw [fn_smMap, Option.bind_some, fo_id, fo_eq, fn_smMap, Option.bind_some, fo_id, fo_eq]
  change pair (some one) (ofCar (M := smObj sphere (indMonad.free.obj Y))
    (pair (some one) (ofCar (M := indMonad.free.obj Y) (h.hom.map V0 m.1)))) = _
  cases ofCar (M := indMonad.free.obj Y) (h.hom.map V0 m.1) with
  | none => rw [pair_none_right, ofCar_mk_none, pair_none_right]; rfl
  | some n => rw [pair_some, ofCar_mk_some, pair_some]; rfl

/-- The pairing `(x, t) ↦ val x` for `t = 0`, `(x, t₀) ↦ 1` for `x` not the base point, and the
base point otherwise. -/
def conePairing {X : Spectrum.{0, 0} univR0} (t₀ : I) (val : X.obj.space V0 → Option Unit)
    (hval : val (X.obj.base V0) = none) :
    SpacePairingHom X.obj (1 : I) sphere.A.obj where
  map V := @ContinuousMap.mk _ _ _ ((sphere).A.obj.topologicalSpace V)
    (fun p => if p.2 = 1 then none else
      if p.2 = 0 then val (cast (congrArg X.obj.space (Subsingleton.elim V V0)) p.1) else
        if p.2 = t₀ ∧ p.1 ≠ X.obj.base V then some () else none) continuous_top
  map_base_left V t := by
    obtain rfl : V = V0 := Subsingleton.elim _ _
    change (if _ then _ else _) = none
    split_ifs with h1 h2 h3
    · rfl
    · exact hval
    · exact absurd rfl h3.2
    · rfl
  map_base_right V x := if_pos rfl
  map_structureMap V W h p t := by
    obtain ⟨x, a⟩ := p
    obtain rfl : V = V0 := Subsingleton.elim _ _
    obtain rfl : W = V0 := Subsingleton.elim _ _
    induction a using OnePoint.rec with
    | infty =>
      rw [X.obj.structureMap_infty]
      change (if _ then _ else _) = none
      split_ifs with h1 h2 h3
      · rfl
      · exact hval
      · exact absurd rfl h3.2
      · rfl
    | coe a =>
      rw [Subsingleton.elim a 0]
      exact congrArg (fun y => if t = 1 then none else if t = 0 then val y else
        if t = t₀ ∧ y ≠ X.obj.base V0 then some () else none) (X.obj.structureMap_self V0 x)

variable (a : Σ q : ℤ, Σ S : IntSphereSpectrum.{0, 0} univR0 q,
  SmashWithSpace.{0, 0, 0} S.spectrum (1 : I))

/-- A map out of a sphere module extends over its cone, with prescribed value at the interior
parameter `t₀`. -/
theorem exists_extend (t₀ : I)
    (b : pointedSmash.freeRModule sphereAlgebra a.2.1.spectrum ⟶ sphereModule) :
    ∃ g : pointedSmash.freeRModule sphereAlgebra a.2.2.spectrum ⟶ sphereModule,
      pointedSmash.sphereCell sphereAlgebra a ≫ g = b ∧
        ∀ (m : Pt (indMonad.free.obj a.2.2.spectrum)) (x : a.2.1.spectrum.obj.space V0) (t : I),
          m.1 = a.2.2.unit.map V0 (x, t) → x ≠ a.2.1.spectrum.obj.base V0 → t ≠ 0 → t ≠ 1 →
            (fn g.hom.hom (point _ m) = some () ↔ t = t₀) := by
  let val : a.2.1.spectrum.obj.space V0 → Option Unit := fun x =>
    if h : x = a.2.1.spectrum.obj.base V0 then none else fn b.hom.hom (point _ ⟨x, h⟩)
  obtain ⟨f, hf, -⟩ := a.2.2.universal sphere.A (conePairing t₀ val (dif_pos rfl))
  have hf' (x : a.2.1.spectrum.obj.space V0) (t : I) :
      f.hom.map V0 (a.2.2.unit.map V0 (x, t)) = if t = 1 then none else if t = 0 then val x else
        if t = t₀ ∧ x ≠ a.2.1.spectrum.obj.base V0 then some () else none :=
    DFunLike.congr_fun (hf V0) (x, t)
  refine ⟨ofSpecHom f, hom_free_ext fun m => ?_, fun m x t hm hx ht0 ht1 => ?_⟩
  · have hc := hf' m.1 0
    rw [if_neg zero_ne_one, if_pos rfl, show val m.1 = fn b.hom.hom (point _ m) from
      dif_neg m.2] at hc
    change fn (ofSpecHom f).hom.hom (fn (pointedSmash.sphereCell sphereAlgebra a).hom.hom
      (point _ m)) = _
    rw [← hc]
    refine (congrArg (fn (ofSpecHom f).hom.hom)
      (freeRModuleMap_point a.2.2.coneInclusion m)).trans ?_
    change fn _ (Option.elim (ofCar (M := indMonad.free.obj a.2.2.spectrum)
      (a.2.2.unit.map V0 (m.1, 0))) none (point _)) = _
    by_cases hm : a.2.2.unit.map V0 (m.1, 0) = a.2.2.spectrum.obj.base V0
    · rw [hm, f.hom.map_base]
      refine (congrArg (fun o => fn (ofSpecHom f).hom.hom (Option.elim o none (point _)))
        (ofCar_pt (indMonad.free.obj a.2.2.spectrum))).trans ?_
      exact fn_base (ofSpecHom f).hom.hom
    · rw [show ofCar (M := indMonad.free.obj a.2.2.spectrum) (a.2.2.unit.map V0 (m.1, 0)) =
        some ⟨_, hm⟩ from dif_neg hm]
      exact ofSpecHom_point f ⟨_, hm⟩
  · rw [ofSpecHom_point, hm, hf', if_neg ht1, if_neg ht0]
    by_cases ht : t = t₀
    · exact iff_of_true (if_pos ⟨ht, hx⟩) ht
    · exact iff_of_false (fun h => absurd ((if_neg fun h' => ht h'.1).symm.trans h)
        (Option.some_ne_none _).symm) ht

/-- The inclusion of a sphere module in its cone is injective. -/
theorem injective_sphereCell :
    Function.Injective (fn (pointedSmash.sphereCell sphereAlgebra a).hom.hom) := by
  intro x y h
  by_contra hxy
  wlog hx : x ≠ pt _ generalizing x y
  · exact this h.symm (Ne.symm hxy) fun hy => hxy ((not_not.1 hx).trans hy.symm)
  -- a map to the sphere that separates the two points extends over the cone
  let b : pointedSmash.freeRModule sphereAlgebra a.2.1.spectrum ⟶ sphereModule :=
    homOfMap (toMk _ (fun z => if z = x then some () else none) (if_neg hx.symm))
  obtain ⟨g, hg, -⟩ := exists_extend a 0 b
  have hb (z) : fn b.hom.hom z = fn g.hom.hom
      (fn (pointedSmash.sphereCell sphereAlgebra a).hom.hom z) :=
    congrArg (fun k : pointedSmash.freeRModule sphereAlgebra a.2.1.spectrum ⟶ sphereModule =>
      fn k.hom.hom z) hg.symm
  have e : fn b.hom.hom x = fn b.hom.hom y := by rw [hb, hb, h]
  have hx' : fn b.hom.hom x = some () := if_pos rfl
  have hy' : fn b.hom.hom y = none := if_neg (Ne.symm hxy)
  exact Option.some_ne_none () (hx'.symm.trans (e.trans hy'))

/-- A sphere spectrum over `ℝ⁰` has a point besides the base point. -/
theorem exists_ne_base : ∃ x : a.2.1.spectrum.obj.space V0, x ≠ a.2.1.spectrum.obj.base V0 := by
  obtain ⟨q, S, C⟩ := a
  cases q with
  | negSucc q =>
    obtain ⟨⟨V, hV⟩, D⟩ := S
    have : V.1.1 = ⊥ := Submodule.eq_bot_of_subsingleton
    rw [this, finrank_bot] at hV
    exact absurd hV (by omega)
  | ofNat q =>
    let x₁ : Sphere q := ((0 : EuclideanSpace ℝ (Fin q)) : OnePoint _)
    let g : SuspensionHom (OnePoint.infty : Sphere q) sphere.A.obj :=
      { map := fun V => @ContinuousMap.mk _ _ _ (sphere.A.obj.topologicalSpace V)
          (fun p => if p.1 = OnePoint.infty ∨ p.2 = OnePoint.infty then none else some ())
          continuous_top
        map_infty := fun _ _ => if_pos (.inl rfl)
        map_base := fun _ _ => if_pos (.inr rfl)
        map_structureMap := fun V W h v b x => by
          change (if _ ∨ _ then _ else _) = OnePoint.elim (OnePoint.some b) none
            (fun _ => if _ ∨ _ then _ else _)
          simp }
    obtain ⟨f, hf, -⟩ := S.universal sphere.A g
    refine ⟨S.unit.map V0 (OnePoint.some 0, x₁), fun h => ?_⟩
    have h' : f.hom.map V0 (S.unit.map V0 (OnePoint.some 0, x₁)) = some () :=
      (DFunLike.congr_fun (hf V0) (OnePoint.some 0, x₁)).trans (if_neg (by simp [x₁]))
    exact Option.some_ne_none () (h'.symm.trans ((congrArg (f.hom.map V0) h).trans
      (f.hom.map_base V0)))

/-- The sphere as a module over itself is not a cell module. -/
theorem not_isCellRModule_selfRModule : ¬ sphereAlgebra.IsCellRModule sphereModule := by
  rintro ⟨X, hX, ⟨c⟩⟩
  rcases isEmpty_or_nonempty c.Cells with hc | ⟨⟨γ⟩⟩
  · let zero : sphereModule ⟶ sphereModule := ObjectProperty.homMk
      ⟨toMk sphere (fun _ => none) rfl, hom_ext' fun x => by
        rcases x with _ | ⟨s, t⟩
        · rfl
        · change toCar ((pair (fo (𝟙 sphere) s) (ofCar (M := sphere) none)).map Prod.snd) = none
          refine (congrArg (fun o : Option (Pt sphere × Pt sphere) => toCar (o.map Prod.snd))
            (congrArg (pair _)
              (show ofCar (M := sphere) none = none from ofCar_pt sphere))).trans ?_
          rw [pair_none_right]
          rfl⟩
    have h := c.hom_ext (φ₁ := 𝟙 sphereModule) (φ₂ := zero) (hX.hom_ext _ _)
      fun γ => isEmptyElim γ
    have h' := congrArg (fun φ : sphereModule ⟶ sphereModule => fn φ.hom.hom one.1) h
    exact Option.some_ne_none _ h'
  -- a map to the sphere that is `1` exactly at the parameter `t₀` of every cell
  have key : ∀ t₀ : I, ∃ ψ : sphereModule ⟶ sphereModule, ∀ t : I, t ≠ 0 → t ≠ 1 →
      ∀ (m : Pt (indMonad.free.obj γ.i.2.2.spectrum)) (x : γ.i.2.1.spectrum.obj.space V0),
        m.1 = γ.i.2.2.unit.map V0 (x, t) → x ≠ γ.i.2.1.spectrum.obj.base V0 →
          (fn ψ.hom.hom (fn γ.ι.hom.hom (point _ m)) = some () ↔ t = t₀) := by
    intro t₀
    choose ext hext hval using fun a b => exists_extend a t₀ b
    obtain ⟨ψ, hψ⟩ := exists_cells_desc c (hX.to sphereModule) ext hext
    refine ⟨ψ, fun t ht0 ht1 m x hm hx => ?_⟩
    obtain ⟨b, hb⟩ := hψ γ
    have := congrArg (fun φ : pointedSmash.freeRModule sphereAlgebra γ.i.2.2.spectrum ⟶
      sphereModule => fn φ.hom.hom (point _ m)) hb
    change fn (γ.ι ≫ ψ).hom.hom (point _ m) = some () ↔ _
    rw [this]
    exact hval _ _ m x t hm hx ht0 ht1
  obtain ⟨x, hx⟩ := exists_ne_base γ.i
  let t₁ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let t₂ : I := ⟨1 / 3, by norm_num, by norm_num⟩
  have ne : ∀ t : I, (t : ℝ) ≠ 0 → (t : ℝ) ≠ 1 → t ≠ 0 ∧ t ≠ 1 := fun t h h' =>
    ⟨fun e => h (by rw [e]; rfl), fun e => h' (by rw [e]; rfl)⟩
  obtain ⟨h10, h11⟩ := ne t₁ (by norm_num [t₁]) (by norm_num [t₁])
  obtain ⟨h20, h21⟩ := ne t₂ (by norm_num [t₂]) (by norm_num [t₂])
  have h12 : t₁ ≠ t₂ := fun e => by
    have := congrArg Subtype.val e
    norm_num [t₁, t₂] at this
  -- the two interior points of the cell are not the base point
  have hne : ∀ t : I, t ≠ 0 → t ≠ 1 →
      γ.i.2.2.unit.map V0 (x, t) ≠ γ.i.2.2.spectrum.obj.base V0 := by
    intro t ht0 ht1 h
    obtain ⟨f, hf, -⟩ := γ.i.2.2.universal sphere.A (conePairing t (fun _ => none) rfl)
    have h' : f.hom.map V0 (γ.i.2.2.unit.map V0 (x, t)) = some () :=
      (DFunLike.congr_fun (hf V0) (x, t)).trans
        ((if_neg ht1).trans ((if_neg ht0).trans (if_pos ⟨rfl, hx⟩)))
    rw [h, f.hom.map_base] at h'
    exact absurd h' (by simp)
  obtain ⟨ψ₁, hψ₁⟩ := key t₁
  obtain ⟨ψ₂, hψ₂⟩ := key t₂
  let p : ∀ t : I, t ≠ 0 → t ≠ 1 → car sphere := fun t ht0 ht1 =>
    fn γ.ι.hom.hom (point _ ⟨_, hne t ht0 ht1⟩)
  have a1 := (hψ₁ t₁ h10 h11 ⟨_, hne t₁ h10 h11⟩ x rfl hx).2 rfl
  have a2 := mt (hψ₁ t₂ h20 h21 ⟨_, hne t₂ h20 h21⟩ x rfl hx).1 h12.symm
  have b2 := (hψ₂ t₂ h20 h21 ⟨_, hne t₂ h20 h21⟩ x rfl hx).2 rfl
  change fn ψ₁.hom.hom (p t₁ h10 h11) = some () at a1
  change ¬fn ψ₁.hom.hom (p t₂ h20 h21) = some () at a2
  change fn ψ₂.hom.hom (p t₂ h20 h21) = some () at b2
  have nb : ∀ (ψ : sphereModule ⟶ sphereModule) (y : car sphere),
      fn ψ.hom.hom y = some () → y = some () := by
    intro ψ y h
    rcases y with _ | ⟨⟩
    · exact absurd ((fn_base ψ.hom.hom).symm.trans h) (Option.some_ne_none ()).symm
    · rfl
  rw [nb ψ₁ _ a1] at a1
  rw [nb ψ₂ _ b2] at a2
  exact a2 a1

/-- The cell of `S⁰`. -/
def cellZero : Σ q : ℤ, Σ S : IntSphereSpectrum.{0, 0} univR0 q,
    SmashWithSpace.{0, 0, 0} S.spectrum (1 : I) :=
  ⟨.ofNat 0, sphereZero, coneZero⟩

/-- The parameter of a point of the cone. -/
def coneVal (m : Pt (indMonad.free.obj coneZero.spectrum)) : I := m.1

/-- The cell of the cofiber. -/
def cofiberCell : pointedSmash.freeRModule sphereAlgebra coneZero.spectrum ⟶ cofiber :=
  homOfMap (toMk _ (fun x : Option (Pt sphere × Pt (smObj sphere (indMonad.free.obj
    coneZero.spectrum))) => x.elim ⟨1, one_ne_zero⟩ fun p => p.2.1.elim ⟨1, one_ne_zero⟩ fun q =>
      if h : coneVal q.2 = 0 then ⟨1, one_ne_zero⟩ else ⟨coneVal q.2, h⟩) rfl)

theorem cofiberCell_point (m : Pt (indMonad.free.obj coneZero.spectrum)) :
    fn cofiberCell.hom.hom (point _ m) = if h : coneVal m = 0 then
      (⟨1, one_ne_zero⟩ : {t : I // t ≠ 0}) else ⟨coneVal m, h⟩ := rfl

/-- The map out of the cofiber given by a map out of the cone. -/
def cofiberDesc {T : sphereAlgebra.Mod}
    (f : pointedSmash.freeRModule sphereAlgebra coneZero.spectrum ⟶ T) : cofiber ⟶ T :=
  homOfMap (ofMk T.obj.carrier (fun z : {t : I // t ≠ 0} =>
    if h : z.1 = 1 then pt T.obj.carrier else fn f.hom.hom (point _ ⟨z.1, h⟩)) (dif_pos rfl))

theorem cofiberDesc_apply {T : sphereAlgebra.Mod}
    (f : pointedSmash.freeRModule sphereAlgebra coneZero.spectrum ⟶ T) (z : {t : I // t ≠ 0}) :
    fn (cofiberDesc f).hom.hom z =
      if h : z.1 = 1 then pt T.obj.carrier else fn f.hom.hom (point _ ⟨z.1, h⟩) := rfl

/-- The map to the zero module. -/
def toZero (M : sphereAlgebra.Mod) : M ⟶ zeroModule :=
  homOfMap (toMk M.obj.carrier (fun _ => PUnit.unit) rfl)

/-- The sphere module goes to the base point of the cofiber. -/
theorem sphereCell_cofiberCell :
    pointedSmash.sphereCell sphereAlgebra cellZero ≫ cofiberCell =
      toZero _ ≫ fromZero cofiber := by
  refine hom_free_ext fun m => ?_
  obtain ⟨x, hx⟩ := m
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe v =>
    refine (congrArg (fn cofiberCell.hom.hom)
      (freeRModuleMap_point coneZero.coneInclusion ⟨_, hx⟩)).trans ?_
    have hne : (show I from coneZero.coneInclusion.hom.map V0 (OnePoint.some v)) ≠ 1 :=
      fun e => zero_ne_one (e : (0 : I) = 1)
    rw [show ofCar (M := indMonad.free.obj coneZero.spectrum)
      (coneZero.coneInclusion.hom.map V0 (OnePoint.some v)) = some ⟨_, hne⟩ from dif_neg hne]
    exact (cofiberCell_point ⟨_, hne⟩).trans (dif_pos rfl)

/-- The cofiber is the pushout of the cone along the map from the sphere module to zero. -/
theorem isPushout_cofiber :
    IsPushout (toZero _) (pointedSmash.sphereCell sphereAlgebra cellZero) (fromZero cofiber)
      cofiberCell := by
  refine ⟨⟨sphereCell_cofiberCell.symm⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => cofiberDesc s.inr)
    (fun s => ?_) (fun s => ?_) (fun s m hl hr => ?_)⟩⟩
  · exact isInitialZero.hom_ext _ _
  · refine hom_free_ext fun m => ?_
    change fn (cofiberDesc s.inr).hom.hom (fn cofiberCell.hom.hom (point _ m)) =
      fn s.inr.hom.hom (point _ m)
    by_cases h : coneVal m = 0
    · rw [(cofiberCell_point m).trans (dif_pos h)]
      have hx : (OnePoint.some 0 : CoordinateFree.Sphere 0) ≠ OnePoint.infty :=
        OnePoint.coe_ne_infty _
      have e := congrArg (fun φ : pointedSmash.freeRModule sphereAlgebra sphereZero.spectrum ⟶
        s.pt => fn φ.hom.hom (point _ ⟨_, hx⟩)) s.condition
      have hc : fn (pointedSmash.sphereCell sphereAlgebra cellZero).hom.hom (point _ ⟨_, hx⟩) =
          point _ m := by
        refine (freeRModuleMap_point coneZero.coneInclusion ⟨_, hx⟩).trans ?_
        rw [show ofCar (M := indMonad.free.obj coneZero.spectrum)
          (coneZero.coneInclusion.hom.map V0 (OnePoint.some 0)) = some m from
            (congrArg ofCar h.symm).trans (ofCar_val m)]
        rfl
      refine ((cofiberDesc_apply _ _).trans (dif_pos rfl)).trans ?_
      refine ((fn_base s.inl.hom.hom).symm.trans e).trans ?_
      exact congrArg (fn s.inr.hom.hom) hc
    · rw [(cofiberCell_point m).trans (dif_neg h)]
      exact (cofiberDesc_apply _ _).trans (dif_neg m.2)
  · refine mod_hom_ext fun z => ?_
    by_cases h : z.1 = 1
    · rw [show z = pt cofiber.obj.carrier from Subtype.ext h]
      exact (fn_base m.hom.hom).trans ((cofiberDesc_apply _ _).trans (dif_pos rfl)).symm
    · refine Eq.trans ?_ ((cofiberDesc_apply _ _).trans (dif_neg h)).symm
      have e : fn cofiberCell.hom.hom (point _ ⟨z.1, h⟩) = z :=
        (cofiberCell_point ⟨z.1, h⟩).trans (dif_neg z.2)
      conv_lhs => rw [← e]
      exact congrArg (fun φ : pointedSmash.freeRModule sphereAlgebra coneZero.spectrum ⟶ s.pt =>
        fn φ.hom.hom (point _ ⟨z.1, h⟩)) hr

/-- The cofiber of the sphere module in its cone is a cell module, with one cell. -/
theorem isCellRModule_cofiber : sphereAlgebra.IsCellRModule cofiber :=
  isCellRModule_of_isPushout sphereAlgebra cellZero isInitialZero isPushout_cofiber

end CellModuleSanity

end
