import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule
import Canon.AlgebraicTopology.Spectrum.SModule.TorExt
import Mathlib.CategoryTheory.Action.Basic
import Canon.Topology.FiberBundle.UniversalPrincipalBundle

universe u v

open CategoryTheory Limits Opposite

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃}

/-- A functorial choice of cofree `R`-modules `F_S(R, M) ≅ S ∧_𝕃 F_𝕃(R, M)` on S-modules `M`, each
with the action of `CofreeRModule`, natural in `M` (`F_S(R, g)` is `S ∧_𝕃 F_𝕃(1, g)`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Proposition III.4.4.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.7.1.
Catalogue: ht-def-coinduction-coextension-of-scalars. -/
structure LSmashStructure.CofreeRModuleFunctor (R : L.SAlgebra) where
  /-- The functor `F_S(R, −) : 𝓜_S → 𝓜_R`. -/
  functor : L.SModule ⥤ R.Mod
  /-- `F_S(R, M) ≅ S ∧_𝕃 F_𝕃(R, M)`. -/
  iso : ∀ M, (functor.obj M).obj.carrier ≅
    (L.smash.obj L.sphere).obj ((L.function.obj (op R.carrier.obj)).obj M.obj)
  iso_naturality : ∀ {M N : L.SModule} (g : M ⟶ N), (functor.map g).hom.hom ≫ (iso N).hom =
    (iso M).hom ≫ (L.smash.obj L.sphere).map ((L.function.obj (op R.carrier.obj)).map g.hom)
  act_eq : ∀ M, L.unitMap.app ((L.smash.obj R.carrier.obj).obj (functor.obj M).obj.carrier) ≫
      (functor.obj M).obj.act ≫ (iso M).hom = (L.smash.obj L.sphere).map
        ((L.smash.obj R.carrier.obj).map ((iso M).hom ≫
          L.unitMap.app ((L.function.obj (op R.carrier.obj)).obj M.obj)) ≫ L.cofreeAct R M.obj)

namespace LSmashStructure.SAlgebra

/-- A *replacement* of an S-algebra `R` by a member of the class `cell`: a map of S-algebras
`λ : ΛR → R` (`λ ∘ η = η`, `λ ∘ φ = φ ∘ (λ ∧ λ)`) from a member `ΛR` of `cell` that is a weak
equivalence of underlying spectra.  The usual *cofibrant replacements* are those where
`cell` is the class of cell S-algebras.  That class is not defined here, so `cell` is an argument;
for other classes the replacement need not be cofibrant, and for the class of all S-algebras `R`
replaces itself.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.4.
See more: Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-con-cofibrant-replacement. -/
structure CofibrantReplacement (R : L.SAlgebra) (cell : L.SAlgebra → Prop) where
  /-- The cell S-algebra `ΛR`. -/
  obj : L.SAlgebra
  isCell : cell obj
  /-- `λ : ΛR → R`. -/
  hom : obj.carrier.obj ⟶ R.carrier.obj
  hom_unit : obj.unit ≫ hom = R.unit
  hom_mul : obj.mul ≫ hom =
    (L.smash.map hom).app _ ≫ (L.smash.obj R.carrier.obj).map hom ≫ R.mul
  /-- `λ` is a weak equivalence. -/
  weq : Spectrum.IsWeakEquivalence hom.f

/-- *Coextension of scalars* `η_# : 𝒟_S → 𝒟_R`, right adjoint to `η^* : 𝒟_R → 𝒟_S`, at an S-module
`M`: `η_#(M) = λ_! F_S(ΛR, M)` for a cofibrant replacement `λ : ΛR → R`, with `λ_!` the derived
extension of scalars, represented by the `R`-module `R ∧_{ΛR} ΓF_S(ΛR, M)` for a cell approximation
`γ : ΓF_S(ΛR, M) → F_S(ΛR, M)` of the cofree `ΛR`-module (`R ∧_{ΛR} −` preserves weak equivalences
between cell modules only). Its class in `𝒟_R` is its image under `𝓜_R → 𝒟_R`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Proposition III.4.4.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.7.1.
Catalogue: ht-def-coinduction-coextension-of-scalars. -/
def coextendScalars [HasCoequalizers 𝕃.Algebra] {R : L.SAlgebra} {cell : L.SAlgebra → Prop}
    (Λ : R.CofibrantReplacement cell) (F : L.CofreeRModuleFunctor Λ.obj)
    (M : L.SModule) (Γ : Λ.obj.CellApprox (F.functor.obj M)) : R.Mod :=
  (extendScalars Λ.hom Λ.hom_unit Λ.hom_mul).obj Γ.obj

/-- `M ∧_R N` of a right and a left `R`-module as an S-module: `λ` is invertible on `(M ∧ R) ∧ N`
and `M ∧ N`, and `S ∧ −` preserves the epimorphism `M ∧ N → M ∧_R N`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Definition 7.1;
§7, after Theorem 7.5; May, Operadic tensor products and smash products, Definition 4.1.
Catalogue: ht-con-derived-tensor-product-relative-topological. -/
def relSmashSModule [HasCoequalizers 𝕃.Algebra] {R : L.SAlgebra} (M : R.RightMod) (N : R.Mod) :
    L.SModule :=
  ⟨relSmash M N, by
    have hA : ∀ A B : 𝕃.Algebra, IsIso (L.unitMap.app A) →
        IsIso (L.unitMap.app ((L.smash.obj A).obj B)) := fun A B _ => by
      rw [(Iso.eq_inv_comp _).2 (L.unitMap_assoc A B)]; infer_instance
    have hM : IsIso (L.unitMap.app M.carrier) := M.isSModule
    have hX := hA _ N.obj.carrier (hA _ R.carrier.obj hM)
    have hY := hA _ N.obj.carrier hM
    have hn : ∀ {X Y : 𝕃.Algebra} (g : X ⟶ Y) [IsIso (L.unitMap.app X)]
        [IsIso (L.unitMap.app Y)],
        g ≫ inv (L.unitMap.app Y) = inv (L.unitMap.app X) ≫ (L.smash.obj L.sphere).map g := by
      intro X Y g _ _
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
      exact (L.unitMap.naturality g).symm
    have hc : (L.smash.map M.ract).app N.obj.carrier ≫ relSmashπ M N =
        ((L.assoc _ _ _).hom ≫ (L.smash.obj M.carrier).map N.obj.act) ≫ relSmashπ M N :=
      coequalizer.condition _ _
    have := (L.adj L.sphere).isLeftAdjoint
    have : Epi (relSmashπ M N) := coequalizer.π_epi
    have : Epi ((L.smash.map (relSmashπ M N)).app L.sphere) :=
      (inferInstance : Epi ((L.smash.flip.obj L.sphere).map (relSmashπ M N)))
    have hE : Epi ((L.smash.obj L.sphere).map (relSmashπ M N)) := by
      have h := L.braid_naturality_right L.sphere (relSmashπ M N)
      rw [← Iso.eq_comp_inv] at h
      rw [h]; infer_instance
    obtain ⟨d, hd⟩ : ∃ d : relSmash M N ⟶ (L.smash.obj L.sphere).obj (relSmash M N),
        relSmashπ M N ≫ d = inv (L.unitMap.app _) ≫ (L.smash.obj L.sphere).map (relSmashπ M N) :=
      ⟨_, coequalizer.π_desc _ (by
        rw [reassoc_of% (hn _), reassoc_of% (hn _), ← Functor.map_comp, ← Functor.map_comp, hc])⟩
    have hl := L.unitMap.naturality (relSmashπ M N)
    dsimp only [Functor.id_obj, Functor.id_map] at hl
    refine ⟨⟨d, ?_, ?_⟩⟩
    · rw [← cancel_epi ((L.smash.obj L.sphere).map (relSmashπ M N)), reassoc_of% hl, hd,
        IsIso.hom_inv_id_assoc, Category.comp_id]
    · refine coequalizer.hom_ext ?_
      change relSmashπ M N ≫ d ≫ _ = relSmashπ M N ≫ 𝟙 _
      rw [reassoc_of% hd, hl, IsIso.inv_hom_id_assoc, Category.comp_id]⟩

/-- The *derived relative smash product* of a right `R`-module `M` and an `R`-module `N`, represented
by the S-module `M ∧_R ΓN` for a cell approximation `ΓN → N`.  One of the two modules has to be
replaced by a cell module, and here it is the left one, since only cell left modules are defined.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Definition 7.1;
§7, after Theorem 7.5; May, Operadic tensor products and smash products, Definition 4.1.
Catalogue: ht-con-derived-tensor-product-relative-topological. -/
def derivedRelSmash [HasCoequalizers 𝕃.Algebra] {R : L.SAlgebra} (M : R.RightMod) {N : R.Mod}
    (Γ : R.CellApprox N) : L.SModule :=
  relSmashSModule M Γ.obj

end LSmashStructure.SAlgebra

namespace LSmashStructure.CommSAlgebra

variable {R : L.CommSAlgebra} [HasCoequalizers 𝕃.Algebra]

/-- The `∧_R`-powers `Mʲ` of an `R`-module `M`, `R` commutative, with `Σⱼ` permuting the factors:
`M⁰ ≅ R`, `M¹ ≅ M`, `M^{j+2} ≅ M ∧_R M^{j+1}` `R`-linearly (`M` a right module by `ρ = μ ∘ τ`),
`σ ∈ Σⱼ₊₁`, fixing the first factor of `M^{j+2}`, acting as `1 ∧_R σ`, and the transposition
`(0 1)` acting as the twist of the first two factors (these generate `Σ_{j+2}`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.5.
See more: Baker, Power operations and coactions in highly commutative homology theories,
arXiv:1309.2323, §1; Bauer, Characteristic classes in topology, geometry, and algebra.
Catalogue: ht-def-symmetric-power. -/
structure SmashPower (M : R.toSAlgebra.Mod) where
  /-- `Mʲ` with its `Σⱼ`-action. -/
  power : ∀ j : ℕ, Action R.toSAlgebra.Mod (Equiv.Perm (Fin j))
  powerZero : (power 0).V ≅ L.selfRModule R.toSAlgebra
  powerOne : (power 1).V ≅ M
  /-- `M` as a right `R`-module. -/
  right : R.toSAlgebra.RightMod
  rightIso : right.carrier ≅ M.obj.carrier
  right_ract : right.ract ≫ rightIso.hom =
    (L.smash.map rightIso.hom).app _ ≫ (L.braid _ _).hom ≫ M.obj.act
  powerSucc : ∀ j, (power (j + 2)).V.obj.carrier ≅ SAlgebra.relSmash right (power (j + 1)).V
  /-- `M^{j+2} ≅ M ∧_R M^{j+1}` is `R`-linear: `M ∧_𝕃 M^{j+1} → M^{j+2}` carries the action of `R`
  on `M` to the action on `M^{j+2}`. -/
  powerSucc_linear : ∀ j, (L.smash.obj R.carrier.obj).map
      (SAlgebra.relSmashπ right (power (j + 1)).V ≫ (powerSucc j).inv) ≫
        (power (j + 2)).V.obj.act =
    (L.assoc _ _ _).inv ≫ (L.smash.map ((L.smash.obj R.carrier.obj).map rightIso.hom ≫
      M.obj.act ≫ rightIso.inv)).app _ ≫ SAlgebra.relSmashπ right _ ≫ (powerSucc j).inv
  powerSucc_act : ∀ j (σ : Equiv.Perm (Fin (j + 1))), SAlgebra.relSmashπ right _ ≫
      (powerSucc j).inv ≫ (InducedCategory.Hom.hom
        ((power (j + 2)).ρ ((finSuccEquiv (j + 1)).symm.permCongr σ.optionCongr))).hom =
    (L.smash.obj right.carrier).map (InducedCategory.Hom.hom ((power (j + 1)).ρ σ)).hom ≫
      SAlgebra.relSmashπ right _ ≫ (powerSucc j).inv
  /-- `(0 1)` acts on `M²` as the twist: `M ∧_𝕃 M → M ∧_R M¹ ≅ M²` (by `M ≅ M¹`) carries `τ` to
  `(0 1)`. -/
  powerTwo_swap : (L.smash.obj right.carrier).map (rightIso.hom ≫ powerOne.inv.hom.hom) ≫
      SAlgebra.relSmashπ right _ ≫ (powerSucc 0).inv ≫
        (InducedCategory.Hom.hom ((power 2).ρ (Equiv.swap 0 1))).hom =
    (L.braid _ _).hom ≫ (L.smash.obj right.carrier).map (rightIso.hom ≫ powerOne.inv.hom.hom) ≫
      SAlgebra.relSmashπ right _ ≫ (powerSucc 0).inv
  /-- `(0 1)` acts on `M^{j+3}` as the twist of the first two factors: the map
  `M ∧_𝕃 (M ∧_𝕃 M^{j+1}) → M ∧_R M^{j+2} ≅ M^{j+3}` carries `α ∘ (τ ∧ 1) ∘ α⁻¹` to `(0 1)`. -/
  powerSucc_swap : ∀ j, (L.smash.obj right.carrier).map
      (SAlgebra.relSmashπ right (power (j + 1)).V ≫ (powerSucc j).inv) ≫
        SAlgebra.relSmashπ right _ ≫ (powerSucc (j + 1)).inv ≫
          (InducedCategory.Hom.hom ((power (j + 3)).ρ (Equiv.swap 0 1))).hom =
    (L.assoc _ _ _).inv ≫ (L.smash.map (L.braid right.carrier right.carrier).hom).app _ ≫
      (L.assoc _ _ _).hom ≫ (L.smash.obj right.carrier).map
        (SAlgebra.relSmashπ right (power (j + 1)).V ≫ (powerSucc j).inv) ≫
          SAlgebra.relSmashπ right _ ≫ (powerSucc (j + 1)).inv

/-- The `j`-th *symmetric power* `Mʲ/Σⱼ`: the colimit in `𝓜_R` of the `Σⱼ`-action on `Mʲ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.5.
See more: Baker, Power operations and coactions in highly commutative homology theories,
arXiv:1309.2323, §1; Blumberg–Cohen–Schlichtkrull, Topological Hochschild homology of Thom spectra
and the free loop space, arXiv:0811.0553.
Catalogue: ht-def-symmetric-power. -/
def SmashPower.symmetricPower {M : R.toSAlgebra.Mod} (P : SmashPower M) (j : ℕ)
    [HasColimit ((Action.functorCategoryEquivalence _ _).functor.obj (P.power j))] :
    R.toSAlgebra.Mod :=
  colimit ((Action.functorCategoryEquivalence _ _).functor.obj (P.power j))

/-- The `j`-th *extended power* `D_j M = (EΣⱼ)₊ ∧_{Σⱼ} Mʲ`: an `R`-module with a map
`ε : EΣⱼ ⊗ Mʲ → D_j M`, each `ε(e, −)` `R`-linear, `ε(σe, σx) = ε(e, x)`, through which every such
map factors uniquely. `EΣⱼ` is a universal principal `Σⱼ`-bundle, `Σⱼ` discrete.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.5.
See more: Baker, Power operations and coactions in highly commutative homology theories,
arXiv:1309.2323, §1; Blumberg–Cohen–Schlichtkrull, Topological Hochschild homology of Thom spectra
and the free loop space, arXiv:0811.0553.
Catalogue: ht-def-extended-power. -/
structure SmashPower.ExtendedPower {M : R.toSAlgebra.Mod} (P : SmashPower M) (j : ℕ)
    [TopologicalSpace (Equiv.Perm (Fin j))] [DiscreteTopology (Equiv.Perm (Fin j))]
    (E : UniversalPrincipalBundle (Equiv.Perm (Fin j))) where
  /-- The `R`-module `D_j M`. -/
  obj : R.toSAlgebra.Mod
  /-- `ε : EΣⱼ ⊗ Mʲ → D_j M`. -/
  unit : TensorHom E.E (P.power j).V.obj.carrier.A.obj obj.obj.carrier.A.obj
  unit_slice : ∀ e, ∃ g : (P.power j).V ⟶ obj, g.hom.hom.f.hom = unit.slice e
  unit_invariant : ∀ σ e V x, unit.map V (σ • e,
    (InducedCategory.Hom.hom ((P.power j).ρ σ)).hom.f.hom.map V x) = unit.map V (e, x)
  universal : ∀ (Y : R.toSAlgebra.Mod)
    (g : TensorHom E.E (P.power j).V.obj.carrier.A.obj Y.obj.carrier.A.obj),
    (∀ e, ∃ h : (P.power j).V ⟶ Y, h.hom.hom.f.hom = g.slice e) →
    (∀ σ e V x, g.map V (σ • e,
      (InducedCategory.Hom.hom ((P.power j).ρ σ)).hom.f.hom.map V x) = g.map V (e, x)) →
    ∃! φ : obj ⟶ Y, ∀ V e x, φ.hom.hom.f.hom.map V (unit.map V (e, x)) = g.map V (e, x)

end LSmashStructure.CommSAlgebra

end CoordinateFree
