/-
The cohomology of Godement's resolution is sheaf cohomology.
-/
import Canon.Lemmas.DeligneWeight.Godement.Basic
import Canon.Lemmas.DeligneWeight.Godement.FlasqueResolution
import Mathlib.Topology.Sheaves.SheafOfFunctions

/-!
# Godement's resolution and sheaf cohomology

The global sections of Godement's resolution of a sheaf `F` of rational vector spaces have the
cohomology `CategoryTheory.Sheaf.H` of the sheaf of abelian groups of `F`.

## Main results

* `ComparisonTheorems.DeligneWeight.nonempty_ker_godement_addEquiv_H`: in the degree `0`.
* `ComparisonTheorems.DeligneWeight.exists_ker_godement_addMonoidHom_H`: in the degree `n + 1`.
-/

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

universe w

namespace ComparisonTheorems.DeligneWeight

variable {X : TopCat.{0}}

/-- The terms of Godement's resolution are sheaves. -/
theorem isSheaf_godement (F : RationalPresheaf X) (n : ℕ) :
    TopCat.Presheaf.IsSheaf (godement F (n + 1)) :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat ℚ)) _).2
    (TopCat.Presheaf.toTypes_isSheaf X fun x => (godement F n).stalk x)

/-- The terms of Godement's resolution are flasque. -/
theorem isFlasque_godement (F : RationalPresheaf X) (n : ℕ) :
    TopCat.Presheaf.IsFlasque (godement F (n + 1)) where
  epi {U V} i := by
    classical
    exact (ModuleCat.epi_iff_surjective _).2 fun s => ⟨fun x => if hx : x.1 ∈ V.unop then
      (s : ∀ x : V.unop, (godement F n).stalk x.1) ⟨x.1, hx⟩ else 0, funext fun x => dif_pos x.2⟩

/-- The sheaves of rational vector spaces on a space. -/
abbrev RationalSheaf (X : TopCat.{0}) : Type 1 :=
  Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)

/-- The sheaf of abelian groups of a sheaf of rational vector spaces. -/
abbrev toGroupSheaf : RationalSheaf X ⥤ GroupSheaf X :=
  sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})

section Exact

variable {F F' F'' : RationalSheaf X} {f : F ⟶ F'} {g : F' ⟶ F''}

/-- A complex of sheaves of rational vector spaces is one of sheaves of abelian groups. -/
theorem toGroupSheaf_map_comp (w : f.hom ≫ g.hom = 0) :
    toGroupSheaf.map f ≫ toGroupSheaf.map g = 0 :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun U => AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun s => congrArg (fun φ => φ.app U s) w

/-- A sequence of sheaves that is exact on stalks is exact. -/
theorem IsStalkExact.exact_toGroupSheaf (h : IsStalkExact f.hom g.hom) (w : f.hom ≫ g.hom = 0) :
    (ShortComplex.mk _ _ (toGroupSheaf_map_comp w)).Exact :=
  exact_of_exists_map_eq fun _ _ hs _ hx => h.exists_restrict_eq hs hx

end Exact

variable (F : RationalSheaf X)

/-- The terms of Godement's resolution of a sheaf, as sheaves. -/
abbrev godementSheaf (q : ℕ) : RationalSheaf X :=
  ⟨godement F.obj (q + 1), isSheaf_godement F.obj q⟩

/-- The map from a sheaf to the first term of its resolution. -/
abbrev toGodementSheaf : F ⟶ godementSheaf F 0 :=
  ⟨toDiscontinuous F.obj⟩

/-- The coboundaries of Godement's resolution, as maps of sheaves. -/
abbrev godementSheafCoboundary (q : ℕ) : godementSheaf F q ⟶ godementSheaf F (q + 1) :=
  ⟨godementCoboundary F.obj (q + 1)⟩

instance : Mono (toGroupSheaf.map (toGodementSheaf F)) :=
  Sheaf.mono_of_injective _ fun U s t h =>
    TopCat.Presheaf.section_ext F U.unop s t fun x hx => congrFun h ⟨x, hx⟩

variable [HasExt.{w} (GroupSheaf X)]

/-- The cohomology `H^0(X, F)` consists of the global sections of the first term of Godement's
resolution that go to zero. -/
theorem nonempty_ker_godement_addEquiv_H :
    Nonempty (LinearMap.ker ((godementCoboundary F.obj 1).app (op ⊤)).hom ≃+
      Sheaf.H (toGroupSheaf.obj F) 0) :=
  nonempty_ker_addEquiv_H (K := fun q => toGroupSheaf.obj (godementSheaf F q))
    (toGroupSheaf.map (toGodementSheaf F)) (toGroupSheaf.map (godementSheafCoboundary F 0)) _
    ((isStalkExact_godementCoboundary F.obj 0).exact_toGroupSheaf (f := toGodementSheaf F)
      (g := godementSheafCoboundary F 0) (godementCoboundary_comp F.obj 0))

/-- **Godement's resolution gives the cohomology of a sheaf** `F` of rational vector spaces:
`H^(n + 1)(X, F)` consists of the cocycles of its global sections up to coboundaries. -/
theorem exists_ker_godement_addMonoidHom_H (n : ℕ) :
    ∃ φ : LinearMap.ker ((godementCoboundary F.obj (n + 2)).app (op ⊤)).hom →+
        Sheaf.H (toGroupSheaf.obj F) (n + 1), Function.Surjective φ ∧
      ∀ z, φ z = 0 ↔ ∃ y, (godementCoboundary F.obj (n + 1)).app (op ⊤) y = z.1 :=
  exists_ker_addMonoidHom_H n (K := fun q => toGroupSheaf.obj (godementSheaf F q))
    (fun q => ⟨fun i =>
      have := (isFlasque_godement F.obj q).epi i
      inferInstanceAs (Epi ((forget₂ _ AddCommGrpCat.{0}).map ((godement F.obj (q + 1)).map i)))⟩)
    (toGroupSheaf.map (toGodementSheaf F)) (fun q => toGroupSheaf.map (godementSheafCoboundary F q))
    _ _ ((isStalkExact_godementCoboundary F.obj 0).exact_toGroupSheaf (f := toGodementSheaf F)
      (g := godementSheafCoboundary F 0) (godementCoboundary_comp F.obj 0))
    fun q => (isStalkExact_godementCoboundary F.obj (q + 1)).exact_toGroupSheaf
      (f := godementSheafCoboundary F q) (g := godementSheafCoboundary F (q + 1))
      (godementCoboundary_comp F.obj (q + 1))

end ComparisonTheorems.DeligneWeight
