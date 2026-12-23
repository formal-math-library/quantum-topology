import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule
import Canon.AlgebraicTopology.Spectrum.SModule.CellModule
/-!
# Tor and Ext for modules over an S-algebra

Cell approximations of modules over an S-algebra, and the groups Tor, Ext, homology and cohomology
that they give.
-/

universe u v

open CategoryTheory Limits Opposite Module

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃}

namespace LSmashStructure.SAlgebra

variable (R : L.SAlgebra)

/-- The *evaluation* `ε : F_R(M, N) ∧_S M → N`: `α`, then `S ∧ (E(M, N) ∧ M → F_𝕃(M, N) ∧ M → N)`,
then `λ_N`, where `F_R(M, N) = S ∧_𝕃 E(M, N)`. The pairing `functionSModuleComp` is adjoint to
`ε ∘ (1 ∧ ε) ∘ α`. Only the underlying `𝕃`-algebra map is given, not an arrow of `R`-modules.
The usual `ε` is the counit of the adjunction of
EKMM Lemma III.6.2 / Proposition III.6.3. Not claimed: that `ε` is a map
of `R`-modules, or the counit of that adjunction.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.6.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-composition-pairing-of-function-r-modules-f-r-n-p-s-f-r-m-n. -/
def evalSModule [HasEqualizers 𝕃.Algebra] (M N : R.Mod) :
    (L.smash.obj (R.functionSModule M N)).obj M.obj.carrier ⟶ N.obj.carrier :=
  (L.assoc L.sphere (R.functionEq M N) M.obj.carrier).hom ≫
    (L.smash.obj L.sphere).map ((L.smash.map (R.functionEqι M N)).app M.obj.carrier ≫
      (L.adj M.obj.carrier).counit.app N.obj.carrier) ≫ L.unitMap.app N.obj.carrier

/-- A *cell approximation* of an `R`-module `M`: a cell `R`-module `ΓM`, built from sphere modules
and their cones, with a weak equivalence `γ : ΓM → M`.
Not proved: that every `R`-module has a cell approximation (EKMM Theorem III.2.10), and that two of them
are homotopy equivalent (by EKMM Theorem III.2.8). Both are known over the linear isometries
monad; over a general smash structure neither is claimed. So `Tor`, `Ext`, homology and cohomology
take the approximation as an argument, and it is not proved that they do not depend on it.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Theorem III.2.10.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §6; Beaudry,
Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, Remark 2.3.2.
Catalogue: ht-def-tor-and-ext. -/
structure CellApprox (M : R.Mod) where
  /-- The cell `R`-module `ΓM`. -/
  obj : R.Mod
  /-- `ΓM` is a cell `R`-module. -/
  isCell : R.IsCellRModule obj
  /-- The approximation `γ : ΓM → M`. -/
  hom : obj ⟶ M
  /-- `γ` is a weak equivalence. -/
  weq : Mod.weakEquivalences R hom

variable {R}

/-- *Topological Tor*: `Tor_n^R(M, N) = πₙ(M ∧_R ΓN)` for a right `R`-module `M` and a left
`R`-module `N` with cell approximation `ΓN → N`, computed at the level `V`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.1.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
8.1.
Catalogue: ht-def-tor-and-ext. -/
def Tor [HasCoequalizers 𝕃.Algebra] (M : R.RightMod) (N : R.Mod) (Γ : CellApprox R N)
    (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1) : Type v :=
  (relSmash M Γ.obj).A.homotopyGroup n V h

/-- *Topological Ext*: `Ext_R^n(M, N) = π_{-n}(F_R(ΓM, N))` for left `R`-modules `M`, `N` with
cell approximation `ΓM → M`, computed at the level `V`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.1.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
8.1.
Catalogue: ht-def-tor-and-ext. -/
def Ext [HasEqualizers 𝕃.Algebra] (M N : R.Mod) (Γ : CellApprox R M) (n : ℤ) (V : 𝕌)
    (h : 0 ≤ -n + finrank ℝ V.1) : Type v :=
  (R.functionSModule Γ.obj N).A.upperHomotopyGroup n V h

/-- *`E'`-homology* of an `R`-module: `E'^R_n(M) = πₙ(E' ∧_R ΓM)` for a right `R`-module `E'`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.1.7.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
8.6; Cohen, Bundles, Homotopy, and Manifolds, Definition 10.10; Beaudry, Campbell, A guide for
computing stable homotopy groups, arXiv:1801.07530.
Catalogue: ht-def-generalized-homology-and-cohomology-theory. -/
def homology [HasCoequalizers 𝕃.Algebra] (E' : R.RightMod) (M : R.Mod) (Γ : CellApprox R M)
    (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1) : Type v :=
  (relSmash E' Γ.obj).A.homotopyGroup n V h

/-- *`E`-cohomology* of an `R`-module: `E^n_R(M) = π_{-n}(F_R(ΓM, E))` for a left `R`-module `E`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.1.7.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
8.6; Cohen, Bundles, Homotopy, and Manifolds, Definition 10.10; Beaudry, Campbell, A guide for
computing stable homotopy groups, arXiv:1801.07530.
Catalogue: ht-def-generalized-homology-and-cohomology-theory. -/
def cohomology [HasEqualizers 𝕃.Algebra] (E M : R.Mod) (Γ : CellApprox R M) (n : ℤ)
    (V : 𝕌) (h : 0 ≤ -n + finrank ℝ V.1) : Type v :=
  (R.functionSModule Γ.obj E).A.upperHomotopyGroup n V h

section Group

variable (n : ℤ) (V : 𝕌)

/-- The group structure on `Tor_n^R(M, N)` when `n + dim V ≥ 1`: that of `πₙ(M ∧_R ΓN)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.1.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
8.1.
Catalogue: ht-def-tor-and-ext. -/
instance instGroupTor [HasCoequalizers 𝕃.Algebra] (M : R.RightMod) (N : R.Mod)
    (Γ : CellApprox R N) (h : 0 ≤ n + finrank ℝ V.1) [Fact (1 ≤ n + finrank ℝ V.1)] :
    Group (Tor M N Γ n V h) :=
  inferInstanceAs (Group (Spectrum.homotopyGroup _ n V h))

/-- The abelian group structure on `Tor_n^R(M, N)` when `n + dim V ≥ 2`: that of `πₙ(M ∧_R ΓN)`.
A multiplicative `CommGroup` on the level-`V` model `π_{n+dim V}((M ∧_R ΓN)(V))` of `Tor_n`,
given only for `n + dim V ≥ 2`. Not claimed: that the group is
independent of the level `V` or of `Γ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.1.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
8.1.
Catalogue: ht-def-tor-and-ext. -/
instance instCommGroupTor [HasCoequalizers 𝕃.Algebra] (M : R.RightMod) (N : R.Mod)
    (Γ : CellApprox R N) (h : 0 ≤ n + finrank ℝ V.1) [hn : Fact (2 ≤ n + finrank ℝ V.1)] :
    CommGroup (Tor M N Γ n V h) :=
  haveI : Fact (1 ≤ n + finrank ℝ V.1) := ⟨by have := hn.out; omega⟩
  { instGroupTor n V M N Γ h with
    mul_comm := (Spectrum.instCommGroupHomotopyGroup _ n V h).mul_comm }

/-- The group structure on `Ext_R^n(M, N)` when `-n + dim V ≥ 1`: that of `π_{-n}(F_R(ΓM, N))`.
A transport device: it resolves to `Spectrum.instGroupHomotopyGroup`, the law of
`π_{-n+dim V}` of the `V`-th space, available only for `-n + dim V ≥ 1`, and merely a `Group`.
Not claimed: that the group is independent of the level `V` or of `Γ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.1.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
8.1.
Catalogue: ht-def-tor-and-ext. -/
instance instGroupExt [HasEqualizers 𝕃.Algebra] (M N : R.Mod) (Γ : CellApprox R M)
    (h : 0 ≤ -n + finrank ℝ V.1) [Fact (1 ≤ -n + finrank ℝ V.1)] :
    Group (Ext M N Γ n V h) :=
  inferInstanceAs (Group (Spectrum.homotopyGroup _ (-n) V h))

/-- The abelian group structure on `Ext_R^n(M, N)` when `-n + dim V ≥ 2`: that of
`π_{-n}(F_R(ΓM, N))`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.1.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
8.1.
Catalogue: ht-def-tor-and-ext. -/
instance instCommGroupExt [HasEqualizers 𝕃.Algebra] (M N : R.Mod) (Γ : CellApprox R M)
    (h : 0 ≤ -n + finrank ℝ V.1) [hn : Fact (2 ≤ -n + finrank ℝ V.1)] :
    CommGroup (Ext M N Γ n V h) :=
  haveI : Fact (1 ≤ -n + finrank ℝ V.1) := ⟨by have := hn.out; omega⟩
  { instGroupExt n V M N Γ h with
    mul_comm := (Spectrum.instCommGroupHomotopyGroup _ (-n) V h).mul_comm }

/-- The group structure on `E'^R_n(M)` when `n + dim V ≥ 1`: that of `πₙ(E' ∧_R ΓM)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.1.7.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
8.6.
Catalogue: ht-def-generalized-homology-and-cohomology-theory. -/
instance instGroupHomology [HasCoequalizers 𝕃.Algebra] (E' : R.RightMod) (M : R.Mod)
    (Γ : CellApprox R M) (h : 0 ≤ n + finrank ℝ V.1) [Fact (1 ≤ n + finrank ℝ V.1)] :
    Group (homology E' M Γ n V h) :=
  inferInstanceAs (Group (Spectrum.homotopyGroup _ n V h))

/-- The abelian group structure on `E'^R_n(M)` when `n + dim V ≥ 2`: that of `πₙ(E' ∧_R ΓM)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.1.7.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
8.6.
Catalogue: ht-def-generalized-homology-and-cohomology-theory. -/
instance instCommGroupHomology [HasCoequalizers 𝕃.Algebra] (E' : R.RightMod) (M : R.Mod)
    (Γ : CellApprox R M) (h : 0 ≤ n + finrank ℝ V.1) [hn : Fact (2 ≤ n + finrank ℝ V.1)] :
    CommGroup (homology E' M Γ n V h) :=
  haveI : Fact (1 ≤ n + finrank ℝ V.1) := ⟨by have := hn.out; omega⟩
  { instGroupHomology n V E' M Γ h with
    mul_comm := (Spectrum.instCommGroupHomotopyGroup _ n V h).mul_comm }

/-- The group structure on `E^n_R(M)` when `-n + dim V ≥ 1`: that of `π_{-n}(F_R(ΓM, E))`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.1.7.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
8.6.
Catalogue: ht-def-generalized-homology-and-cohomology-theory. -/
instance instGroupCohomology [HasEqualizers 𝕃.Algebra] (E M : R.Mod) (Γ : CellApprox R M)
    (h : 0 ≤ -n + finrank ℝ V.1) [Fact (1 ≤ -n + finrank ℝ V.1)] :
    Group (cohomology E M Γ n V h) :=
  inferInstanceAs (Group (Spectrum.homotopyGroup _ (-n) V h))

/-- The abelian group structure on `E^n_R(M)` when `-n + dim V ≥ 2`: that of
`π_{-n}(F_R(ΓM, E))`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.1.7.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
8.6; Cohen, Bundles, Homotopy, and Manifolds, Definition 10.10; Beaudry, Campbell, A guide for
computing stable homotopy groups, arXiv:1801.07530.
Catalogue: ht-def-generalized-homology-and-cohomology-theory. -/
instance instCommGroupCohomology [HasEqualizers 𝕃.Algebra] (E M : R.Mod)
    (Γ : CellApprox R M) (h : 0 ≤ -n + finrank ℝ V.1)
    [hn : Fact (2 ≤ -n + finrank ℝ V.1)] :
    CommGroup (cohomology E M Γ n V h) :=
  haveI : Fact (1 ≤ -n + finrank ℝ V.1) := ⟨by have := hn.out; omega⟩
  { instGroupCohomology n V E M Γ h with
    mul_comm := (Spectrum.instCommGroupHomotopyGroup _ (-n) V h).mul_comm }

end Group

end LSmashStructure.SAlgebra

namespace LSmashStructure.CommSAlgebra

variable [HasEqualizers 𝕃.Algebra] [HasCoequalizers 𝕃.Algebra] (R : L.CommSAlgebra)
  (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _)

/-- The *composition pairing of function `R`-modules* `π : F_R(M, N) ∧_R F_R(K, M) → F_R(K, N)`
over a commutative S-algebra `R`, commuting with the action maps: the right action `(f r)(m) = f(r m)`
on `F_R(M, N)`, the left actions `(r g)(k) = g(r k)` on `F_R(K, M)` and `(r h)(k) = h(r k)` on
`F_R(K, N)` (all read through `ε`), the action `r(f ∧ g) = f ∧ r g` on `F_R(M, N) ∧_R F_R(K, M)`,
and `π` with `π ∘ (M ∧_S N → M ∧_R N) = functionSModuleComp`, commuting with the actions.
An approximation: the actions are data pinned by their laws, not built from `M`, and the type is
not shown inhabited. Not claimed: that the actions are unique; that `sact` is associative and
unital (no such fields: it is only the map fixed by `sact_eq`), or that `F_R(M, N) ∧_R F_R(K, M)`
is an S-module (so `π` commutes with the action maps, its source not yet an object of `R.Mod`);
that `π` is associative, `R`-unital
(against `η : R → F_R(M, M)`, the adjoint of `λ : R ∧_R M → M`) or natural in `K`, `M`, `N`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §7, eq. (6);
Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Proposition 1.3.2.
Catalogue: ht-con-composition-pairing-of-function-r-modules-f-r-m-n-r-f-r-l-m. -/
structure CompositionPairing (K M N : R.Mod) where
  /-- The right action `F_R(M, N) ∧ R → F_R(M, N)`. -/
  ract : (L.smash.obj (R.functionSModule M N)).obj R.carrier.obj ⟶ R.functionSModule M N
  /-- `ρ ∘ (ρ ∧ 1) = ρ ∘ (1 ∧ φ) ∘ α`: `(f r) r' = f (r r')`. -/
  ract_assoc : (L.smash.map ract).app R.carrier.obj ≫ ract =
    (L.assoc _ R.carrier.obj R.carrier.obj).hom ≫ (L.smash.obj _).map R.mul ≫ ract
  /-- `ρ ∘ (1 ∧ η) = λ ∘ τ`. -/
  ract_unit : (L.smash.obj _).map R.unit ≫ ract = (L.braid _ L.sphere).hom ≫ L.unitMap.app _
  /-- `ε ∘ (ρ ∧ 1) = ε ∘ (1 ∧ μ_M) ∘ α`: `(f r)(m) = f(r m)`. -/
  ract_eval : (L.smash.map ract).app M.obj.carrier ≫ R.evalSModule M N =
    (L.assoc _ R.carrier.obj M.obj.carrier).hom ≫ (L.smash.obj _).map M.obj.act ≫
      R.evalSModule M N
  /-- `F_R(M, N)` is an S-module. -/
  isSModule_right : L.IsSModule (R.functionSModule M N)
  /-- The left action `R ∧ F_R(K, M) → F_R(K, M)`. -/
  act : (L.smash.obj R.carrier.obj).obj (R.functionSModule K M) ⟶ R.functionSModule K M
  /-- `μ ∘ (φ ∧ 1) = μ ∘ (1 ∧ μ) ∘ α`: `(r r') g = r (r' g)`. -/
  act_assoc : (L.smash.map R.mul).app _ ≫ act =
    (L.assoc R.carrier.obj R.carrier.obj _).hom ≫ (L.smash.obj R.carrier.obj).map act ≫ act
  /-- `μ ∘ (η ∧ 1) = λ`. -/
  act_unit : (L.smash.map R.unit).app _ ≫ act = L.unitMap.app _
  /-- `ε ∘ (μ ∧ 1) = ε ∘ (1 ∧ μ_K) ∘ α ∘ (τ ∧ 1)`: `(r g)(k) = g(r k)`. -/
  act_eval : (L.smash.map act).app K.obj.carrier ≫ R.evalSModule K M =
    (L.smash.map (L.braid _ _).hom).app K.obj.carrier ≫ (L.assoc _ R.carrier.obj _).hom ≫
      (L.smash.obj _).map K.obj.act ≫ R.evalSModule K M
  /-- `F_R(K, M)` is an S-module. -/
  isSModule_left : L.IsSModule (R.functionSModule K M)
  /-- The pairing `π : F_R(M, N) ∧_R F_R(K, M) → F_R(K, N)`. -/
  pairing : SAlgebra.relSmash
      (⟨R.functionSModule M N, ract, ract_assoc, ract_unit, isSModule_right⟩ : R.RightMod)
      (⟨⟨R.functionSModule K M, act, act_assoc, act_unit⟩, isSModule_left⟩ : R.Mod) ⟶
    R.functionSModule K N
  /-- `π ∘ (F_R(M, N) ∧_S F_R(K, M) → F_R(M, N) ∧_R F_R(K, M)) = functionSModuleComp`. -/
  pairing_eq : SAlgebra.relSmashπ _ _ ≫ pairing = R.functionSModuleComp hsymm K M N
  /-- The left action `R ∧ F_R(K, N) → F_R(K, N)`. -/
  tact : (L.smash.obj R.carrier.obj).obj (R.functionSModule K N) ⟶ R.functionSModule K N
  /-- `μ ∘ (φ ∧ 1) = μ ∘ (1 ∧ μ) ∘ α`: `(r r') h = r (r' h)`. -/
  tact_assoc : (L.smash.map R.mul).app _ ≫ tact =
    (L.assoc R.carrier.obj R.carrier.obj _).hom ≫ (L.smash.obj R.carrier.obj).map tact ≫ tact
  /-- `μ ∘ (η ∧ 1) = λ`. -/
  tact_unit : (L.smash.map R.unit).app _ ≫ tact = L.unitMap.app _
  /-- `ε ∘ (μ ∧ 1) = ε ∘ (1 ∧ μ_K) ∘ α ∘ (τ ∧ 1)`: `(r h)(k) = h(r k)`. -/
  tact_eval : (L.smash.map tact).app K.obj.carrier ≫ R.evalSModule K N =
    (L.smash.map (L.braid _ _).hom).app K.obj.carrier ≫ (L.assoc _ R.carrier.obj _).hom ≫
      (L.smash.obj _).map K.obj.act ≫ R.evalSModule K N
  /-- `F_R(K, N)` is an S-module. -/
  isSModule_target : L.IsSModule (R.functionSModule K N)
  /-- The action `R ∧ (F_R(M, N) ∧_R F_R(K, M)) → F_R(M, N) ∧_R F_R(K, M)`. -/
  sact : (L.smash.obj R.carrier.obj).obj (SAlgebra.relSmash
      (⟨R.functionSModule M N, ract, ract_assoc, ract_unit, isSModule_right⟩ : R.RightMod)
      (⟨⟨R.functionSModule K M, act, act_assoc, act_unit⟩, isSModule_left⟩ : R.Mod)) ⟶
    SAlgebra.relSmash
      (⟨R.functionSModule M N, ract, ract_assoc, ract_unit, isSModule_right⟩ : R.RightMod)
      (⟨⟨R.functionSModule K M, act, act_assoc, act_unit⟩, isSModule_left⟩ : R.Mod)
  /-- `R` acts through `F_R(K, M)`: `r(f ∧ g) = f ∧ r g` on the quotient map. -/
  sact_eq : (L.smash.obj R.carrier.obj).map (SAlgebra.relSmashπ _ _) ≫ sact =
    L.shuffle R.carrier.obj (R.functionSModule M N) (R.functionSModule K M) ≫
      (L.smash.obj (R.functionSModule M N)).map act ≫ SAlgebra.relSmashπ
        (⟨R.functionSModule M N, ract, ract_assoc, ract_unit, isSModule_right⟩ : R.RightMod)
        (⟨⟨R.functionSModule K M, act, act_assoc, act_unit⟩, isSModule_left⟩ : R.Mod)
  /-- `π` commutes with the action maps: `π(r x) = r π(x)`. -/
  pairing_linear : (L.smash.obj R.carrier.obj).map pairing ≫ tact = sact ≫ pairing

end LSmashStructure.CommSAlgebra

end CoordinateFree
