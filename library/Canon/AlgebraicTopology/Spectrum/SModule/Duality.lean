import Canon.AlgebraicTopology.Spectrum.SModule.TorExt
/-!
# Duality for modules over a commutative S-algebra

Smash products and function modules over a commutative S-algebra, the dual of a module, and strongly
dualizable modules.
-/

universe u v

open CategoryTheory Limits Opposite

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃}

namespace LSmashStructure.CommSAlgebra

variable [HasEqualizers 𝕃.Algebra] [HasCoequalizers 𝕃.Algebra] (R : L.CommSAlgebra)
  (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _)

/-- A left `R`-module `M` as a right `R`-module over commutative `R`: `ρ = μ ∘ τ : M ∧ R → M`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Definition 7.1;
§7, before Proposition 7.6; eq. (7); Malkiewich, Spectra and stable homotopy theory, Lemma 4.1.14.
Catalogue: ht-con-natural-map-f-r-l-m-r-n-f-r-l-m-r-n. -/
abbrev rightMod (M : R.Mod) : R.RightMod where
  carrier := M.obj.carrier
  ract := (L.braid _ _).hom ≫ M.obj.act
  ract_assoc := by
    have braid_smash_eq : ∀ A B C : 𝕃.Algebra, (L.braid ((L.smash.obj A).obj B) C).hom =
        (L.assoc A B C).hom ≫ (L.smash.obj A).map (L.braid B C).hom ≫ (L.assoc A C B).inv ≫
          (L.smash.map (L.braid A C).hom).app B ≫ (L.assoc C A B).hom := fun A B C => by
      have e : ∀ X Y, (L.braid X Y).hom = (L.braid Y X).inv := fun X Y =>
        (Iso.hom_comp_eq_id (L.braid Y X)).1 (hsymm Y X)
      have hx := L.hexagon C A B
      rw [← Iso.eq_inv_comp] at hx
      rw [e _ C, e B C, e A C]
      symm
      rw [← Iso.hom_comp_eq_id, reassoc_of% hx]
      simp only [Iso.map_hom_inv_id_assoc, Iso.hom_inv_id_assoc, Iso.map_hom_inv_id_app_assoc,
        Iso.inv_hom_id]
    have key : (L.braid ((L.smash.obj R.carrier.obj).obj M.obj.carrier) R.carrier.obj).hom ≫
        (L.smash.obj R.carrier.obj).map M.obj.act ≫ M.obj.act =
        (L.assoc _ _ _).hom ≫ (L.smash.obj R.carrier.obj).map (L.braid _ _).hom ≫
          (L.smash.obj R.carrier.obj).map M.obj.act ≫ M.obj.act := by
      rw [braid_smash_eq]
      simp only [Category.assoc]
      rw [← M.obj.act_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, R.mul_comm,
        M.obj.act_assoc, Iso.inv_hom_id_assoc]
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc,
      reassoc_of% (L.braid_naturality_left M.obj.act R.carrier.obj), key,
      reassoc_of% (L.braid_naturality_right M.obj.carrier R.mul), M.obj.act_assoc,
      reassoc_of% (L.hexagon M.obj.carrier R.carrier.obj R.carrier.obj)]
  ract_unit := by
    rw [reassoc_of% (L.braid_naturality_right M.obj.carrier R.unit), M.obj.act_unit]
  isSModule := M.property

/-- The `R`-module `M ∧_R N` (`R` commutative): an `R`-module with an isomorphism to the
coequalizer `M ∧_R N`, acting through `N`: `r(m ∧ n) = m ∧ rn`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Definition 7.1;
§7, before Proposition 7.6; eq. (7); Malkiewich, Spectra and stable homotopy theory, Lemma 4.1.14.
Catalogue: ht-con-natural-map-f-r-l-m-r-n-f-r-l-m-r-n. -/
structure SmashMod (M N : R.Mod) where
  /-- The `R`-module `M ∧_R N`. -/
  toMod : R.Mod
  /-- Its underlying S-module is the coequalizer `M ∧_R N`. -/
  iso : toMod.obj.carrier ≅ SAlgebra.relSmash (R.rightMod hsymm M) N
  /-- `R` acts through `N`: `r(m ∧ n) = m ∧ rn` on the quotient `M ∧ N → M ∧_R N`. -/
  act_eq : (L.smash.obj R.carrier.obj).map (SAlgebra.relSmashπ (R.rightMod hsymm M) N ≫ iso.inv) ≫
      toMod.obj.act = L.shuffle R.carrier.obj M.obj.carrier N.obj.carrier ≫
        (L.smash.obj M.obj.carrier).map N.obj.act ≫ SAlgebra.relSmashπ (R.rightMod hsymm M) N ≫
          iso.inv

/-- The `R`-module `F_R(K, M)` (`R` commutative): an action on the function S-module with
`(r f)(k) = f(r k)`, read through `ε`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Definition 7.1;
§7, before Proposition 7.6; eq. (7); Malkiewich, Spectra and stable homotopy theory, Lemma 4.1.14.
Catalogue: ht-con-natural-map-f-r-l-m-r-n-f-r-l-m-r-n. -/
structure FunctionMod (K M : R.Mod) where
  /-- The action `R ∧ F_R(K, M) → F_R(K, M)`. -/
  act : (L.smash.obj R.carrier.obj).obj (R.functionSModule K M) ⟶ R.functionSModule K M
  /-- The action is associative: `(rs)f = r(sf)`. -/
  act_assoc : (L.smash.map R.mul).app _ ≫ act =
    (L.assoc R.carrier.obj R.carrier.obj _).hom ≫ (L.smash.obj R.carrier.obj).map act ≫ act
  /-- The action is unital: the unit of `R` acts through `λ`. -/
  act_unit : (L.smash.map R.unit).app _ ≫ act = L.unitMap.app _
  /-- `(r f)(k) = f(r k)`, read through the evaluation `ε : F_R(K, M) ∧ K → M`. -/
  act_eval : (L.smash.map act).app K.obj.carrier ≫ R.evalSModule K M =
    (L.smash.map (L.braid _ _).hom).app K.obj.carrier ≫ (L.assoc _ R.carrier.obj _).hom ≫
      (L.smash.obj _).map K.obj.act ≫ R.evalSModule K M
  /-- `F_R(K, M)` is an S-module. -/
  isSModule : L.IsSModule (R.functionSModule K M)

variable {R} in
/-- The `R`-module `F_R(K, M)` carried by a `FunctionMod`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Definition 7.1;
§7, before Proposition 7.6; eq. (7); Malkiewich, Spectra and stable homotopy theory, Lemma 4.1.14.
Catalogue: ht-con-natural-map-f-r-l-m-r-n-f-r-l-m-r-n. -/
abbrev FunctionMod.toMod {K M : R.Mod} (F : R.FunctionMod K M) : R.Mod :=
  ⟨⟨R.functionSModule K M, F.act, F.act_assoc, F.act_unit⟩, F.isSModule⟩

/-- The *`R`-linear dual* `D_R M = F_R(M, R)` of an `R`-module.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §7, after Theorem
7.10; Beaudry–Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, 2.7; Cohen,
Bundles, Manifolds, and Homotopy, Definition 10.28.
See more: Lurie, Elliptic Cohomology II: Orientations, Example 1.3.2 (p. 31).
Catalogue: ht-def-spanier-whitehead-dual-2. -/
def dual (M : R.Mod) : 𝕃.Algebra := R.functionSModule M (L.selfRModule R.toSAlgebra)

/-- Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7. See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §7, after
Theorem 7.10; Beaudry, Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530,
2.7; Cohen, Bundles, Manifolds, and Homotopy, Definition 10.28 (auxiliary; the standard notion is `ε
: D_R M ∧_R M → R`).
Catalogue: ht-def-spanier-whitehead-dual-2. -/
def dualEval (M : R.Mod) : (L.smash.obj (R.functionSModule M (L.selfRModule R.toSAlgebra))).obj
    M.obj.carrier ⟶ R.carrier.obj :=
  R.evalSModule M (L.selfRModule R.toSAlgebra)

/-- The *natural map* `ν : F_R(K, M) ∧_R N → F_R(K, M ∧_R N)`, `ν(f ∧ n)(k) = f(k) ∧ n`: a map of
`R`-modules whose adjoint is `(F ∧ N) ∧ K → (F ∧ K) ∧ N → M ∧ N → M ∧_R N`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Definition 7.1;
§7, before Proposition 7.6; eq. (7); Malkiewich, Spectra and stable homotopy theory, Lemma 4.1.14.
Catalogue: ht-con-natural-map-f-r-l-m-r-n-f-r-l-m-r-n. -/
structure NuMap {K M N : R.Mod} (F : R.FunctionMod K M) (D : R.SmashMod hsymm F.toMod N)
    (T : R.SmashMod hsymm M N) (G : R.FunctionMod K T.toMod) where
  /-- `ν`. -/
  hom : D.toMod ⟶ G.toMod
  /-- The `ε`-adjoint of `ν ∘ π` is `(f ∧ n) ∧ k ↦ f(k) ∧ n`, followed by the quotient. -/
  hom_eval : (L.smash.map (SAlgebra.relSmashπ (R.rightMod hsymm F.toMod) N ≫ D.iso.inv ≫
      hom.hom.hom)).app K.obj.carrier ≫ R.evalSModule K T.toMod =
    (L.assoc (R.functionSModule K M) N.obj.carrier K.obj.carrier).hom ≫
      (L.smash.obj _).map (L.braid N.obj.carrier K.obj.carrier).hom ≫
      (L.assoc _ K.obj.carrier N.obj.carrier).inv ≫
      (L.smash.map (R.evalSModule K M)).app N.obj.carrier ≫
      SAlgebra.relSmashπ (R.rightMod hsymm M) N ≫ T.iso.inv

/-- The specialisation `ν : D_R M ∧_R M → F_R(M, M)` of (7.6) along `F_R(1, λ)`,
`ν(f ∧ x)(y) = f(y) x`: a map of `R`-modules with that adjoint.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §7, eq. (8).
Catalogue: ht-con-specialization-of-to-d-r-m-r-m-f-r-m-m. -/
structure DualNu {M : R.Mod} (F : R.FunctionMod M (L.selfRModule R.toSAlgebra))
    (D : R.SmashMod hsymm F.toMod M) (E : R.FunctionMod M M) where
  /-- `ν`. -/
  hom : D.toMod ⟶ E.toMod
  /-- The `ε`-adjoint of `ν ∘ π` is `(f ∧ x) ∧ y ↦ f(y) x`. -/
  hom_eval : (L.smash.map (SAlgebra.relSmashπ (R.rightMod hsymm F.toMod) M ≫ D.iso.inv ≫
      hom.hom.hom)).app M.obj.carrier ≫ R.evalSModule M M =
    (L.assoc (R.functionSModule M (L.selfRModule R.toSAlgebra)) M.obj.carrier
        M.obj.carrier).hom ≫ (L.smash.obj _).map (L.braid M.obj.carrier M.obj.carrier).hom ≫
      (L.assoc _ M.obj.carrier M.obj.carrier).inv ≫
      (L.smash.map (R.dualEval M)).app M.obj.carrier ≫ M.obj.act

set_option hygiene false in
local notation "𝒬" => (SAlgebra.Mod.weakEquivalences R.toSAlgebra).Q

/-- *Strong duality data* for an `R`-module `M`, taken in the stable category through a cell
approximation `γ : ΓM → M` (by our reading, `M` is strongly dualizable in EKMM's sense when it
has some): `D_R ΓM`, `F_R(ΓM, ΓM)`, `ΓM ∧_R D_R ΓM ≅ D_R ΓM ∧_R ΓM` (the twist), `ν` of (7.7), the
`R`-map `η : R → F_R(ΓM, ΓM)` adjoint to the action, and a coevaluation `η̃ : R → ΓM ∧_R D_R ΓM`
in `𝒟_R` with `ν ∘ τ ∘ η̃ = η` (diagram (7.8)).
By our reading, not on the cited pages: the point-set functors on the cell module `ΓM` are the
derived functors of EKMM III.7.1 at `M`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §7, diagram
(9).
Catalogue: ht-def-dualizable-object. -/
structure StronglyDualizable (M : R.Mod) (Γ : SAlgebra.CellApprox R.toSAlgebra M) where
  /-- `D_R ΓM` as an `R`-module. -/
  dualMod : R.FunctionMod Γ.obj (L.selfRModule R.toSAlgebra)
  /-- `F_R(ΓM, ΓM)` as an `R`-module. -/
  endMod : R.FunctionMod Γ.obj Γ.obj
  /-- `ΓM ∧_R D_R ΓM`. -/
  left : R.SmashMod hsymm Γ.obj dualMod.toMod
  /-- `D_R ΓM ∧_R ΓM`. -/
  right : R.SmashMod hsymm dualMod.toMod Γ.obj
  /-- The twist `ΓM ∧_R D_R ΓM ≅ D_R ΓM ∧_R ΓM`, induced by `τ`. -/
  twist : left.toMod ≅ right.toMod
  /-- The twist is `τ` on the quotients: `twist ∘ π = π ∘ τ`. -/
  twist_eq : SAlgebra.relSmashπ (R.rightMod hsymm Γ.obj) dualMod.toMod ≫ left.iso.inv ≫
      twist.hom.hom.hom =
    (L.braid _ _).hom ≫ SAlgebra.relSmashπ (R.rightMod hsymm dualMod.toMod) Γ.obj ≫ right.iso.inv
  /-- `ν : D_R ΓM ∧_R ΓM → F_R(ΓM, ΓM)`. -/
  nu : R.DualNu hsymm dualMod right endMod
  /-- `η : R → F_R(ΓM, ΓM)`, adjoint to the action `R ∧ ΓM → ΓM`. -/
  eta : L.selfRModule R.toSAlgebra ⟶ endMod.toMod
  /-- The `ε`-adjoint of `η` is the action: `ε ∘ (η ∧ 1) = μ`. -/
  eta_eval : (L.smash.map eta.hom.hom).app Γ.obj.obj.carrier ≫ R.evalSModule Γ.obj Γ.obj =
    Γ.obj.obj.act
  /-- The coevaluation `η̃ : R → ΓM ∧_R D_R ΓM` in `𝒟_R`. -/
  coev : (𝒬).obj (L.selfRModule R.toSAlgebra) ⟶ (𝒬).obj left.toMod
  /-- Diagram (7.8) commutes in `𝒟_R`: `ν ∘ τ ∘ η̃ = η`. -/
  comm : coev ≫ (𝒬).map twist.hom ≫ (𝒬).map nu.hom = (𝒬).map eta

end LSmashStructure.CommSAlgebra

end CoordinateFree
