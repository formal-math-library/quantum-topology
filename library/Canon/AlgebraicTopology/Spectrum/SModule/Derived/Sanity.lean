import Canon.Lemmas.Topology.FiberBundle.UniversalPrincipalBundle
import Canon.AlgebraicTopology.Spectrum.SModule.Derived

section

universe u v

open CategoryTheory Limits Opposite

noncomputable section

/-- Non-instance: `Σ₂` acts freely on no subsingleton space, so a point is not an `EΣ₂`. Catches an
`EΣⱼ` without freeness, which would make `D_j M` the orbit object `Mʲ/Σⱼ`.
Catalogue: ht-def-extended-power. -/
theorem UniversalPrincipalBundle.not_subsingleton_perm_two
    [TopologicalSpace (Equiv.Perm (Fin 2))] [DiscreteTopology (Equiv.Perm (Fin 2))]
    (E : UniversalPrincipalBundle (Equiv.Perm (Fin 2))) : ¬ Subsingleton E.E := by
  intro _
  have h := E.free (Equiv.swap 0 1) ((ContractibleSpace.hequiv_unit E.E).some.invFun ())
    (Subsingleton.elim _ _)
  exact absurd h (by decide)

/-- Non-instance: no indiscrete space is an `EΣ₂`; in particular `Σ₂` acting on itself with the
indiscrete topology is not (its translation function `Σ₂ ×_{BΣ₂} Σ₂ → Σ₂` is not continuous).
Catches an `EΣⱼ` that is only a contractible free `Σⱼ`-space, with no principal-bundle condition.
Catalogue: ht-def-extended-power. -/
theorem UniversalPrincipalBundle.not_indiscreteTopology_perm_two
    [TopologicalSpace (Equiv.Perm (Fin 2))] [DiscreteTopology (Equiv.Perm (Fin 2))]
    (E : UniversalPrincipalBundle (Equiv.Perm (Fin 2))) : ¬ IndiscreteTopology E.E := by
  intro _
  obtain ⟨τ, hτc, hτ⟩ := E.exists_translation
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let e : E.E := (ContractibleSpace.hequiv_unit E.E).some.invFun ()
  let p : {p : E.E × E.E // Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 2)) E.E) p.1 =
      Quotient.mk _ p.2} := ⟨(e, e), rfl⟩
  let q : {p : E.E × E.E // Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 2)) E.E) p.1 =
      Quotient.mk _ p.2} :=
    ⟨(e, s • e),
      Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_smul s _))⟩
  have hpq : τ p = τ q := (((subtype_inseparable_iff p q).2
    ((Inseparable.all _ _).prod (Inseparable.all _ _))).map hτc).eq
  have h1 : τ p = 1 := E.free _ _ (hτ p)
  have h2 := hτ q
  rw [← hpq, h1, one_smul] at h2
  exact absurd (E.free s _ h2.symm) (by decide)

/-- Degenerate case: a point, with the trivial action, is an `EΣ₁`. Catches a definition of `EΣⱼ`
too strong for the trivial group (a nontrivial action or a non-point model required).
Catalogue: ht-def-extended-power. -/
theorem UniversalPrincipalBundle.nonempty_perm_one
    [TopologicalSpace (Equiv.Perm (Fin 1))] [DiscreteTopology (Equiv.Perm (Fin 1))] :
    Nonempty (UniversalPrincipalBundle (Equiv.Perm (Fin 1))) :=
  have : Subsingleton (Equiv.Perm (Fin 1)) :=
    ⟨fun _ _ => Equiv.ext fun _ => Subsingleton.elim _ _⟩
  let _ : MulAction (Equiv.Perm (Fin 1)) PUnit :=
    { smul := fun _ e => e, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul (Equiv.Perm (Fin 1)) PUnit := ⟨continuous_snd⟩
  ⟨{ E := PUnit
     free := fun _ _ _ => Subsingleton.elim _ _
     isNumerable := .of_paracompactSpace (fun _ _ _ => Subsingleton.elim _ _)
       (fun b => ⟨Set.univ, isOpen_univ, Set.mem_univ b, fun _ => PUnit.unit, continuous_const,
         fun y => Quotient.inductionOn y.1 fun _ => rfl⟩)
       ⟨fun _ => 1, continuous_const, fun _ => rfl⟩ }⟩

/-- The colimit of an action of a subsingleton group is the object acted on. -/
def CategoryTheory.Action.isColimitOfSubsingleton {C : Type*} [Category C] {G : Type*} [Group G]
    [Subsingleton G] (X : Action C G) :
    IsColimit (Cocone.mk (F := (Action.functorCategoryEquivalence C G).functor.obj X) X.V
      { app := fun _ => 𝟙 X.V
        naturality := fun _ _ g => by
          change X.ρ g ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
          rw [Subsingleton.elim (α := G) g 1, map_one]
          rfl }) where
  desc s := s.ι.app (SingleObj.star G)
  fac _ _ := Category.id_comp _
  uniq _ m hm := (Category.id_comp m).symm.trans (hm _)

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- The identity of a spectrum is a weak equivalence. -/
private theorem isWeakEquivalence_id (X : Spectrum.{u, v} 𝕌) :
    Spectrum.IsWeakEquivalence (𝟙 X) := by
  intro V k x
  refine ⟨fun a b hab => ?_, fun b => ⟨b, ?_⟩⟩
  · induction a using Quotient.inductionOn'
    induction b using Quotient.inductionOn'
    exact hab
  · induction b using Quotient.inductionOn'
    rfl

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃}

/-- `F_S(R, g)` is `S ∧_𝕃 F_𝕃(1, g)` under the identifications `F_S(R, M) ≅ S ∧_𝕃 F_𝕃(R, M)`.
Catches unnatural identifications, leaving the functor's action on maps arbitrary.
Catalogue: ht-def-coinduction-coextension-of-scalars. -/
theorem LSmashStructure.CofreeRModuleFunctor.map_hom_eq {R : L.SAlgebra}
    (F : L.CofreeRModuleFunctor R) {M N : L.SModule} (g : M ⟶ N) :
    (F.functor.map g).hom.hom = (F.iso M).hom ≫
      (L.smash.obj L.sphere).map ((L.function.obj (op R.carrier.obj)).map g.hom) ≫
        (F.iso N).inv := by
  rw [← Category.assoc, ← F.iso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Agreement with `CofreeRModule`: every value of a cofree module functor is a cofree module.
Catches values carrying an action other than the cofree one (a changed `act_eq`).
Catalogue: ht-def-coinduction-coextension-of-scalars. -/
theorem LSmashStructure.CofreeRModuleFunctor.nonempty_cofreeRModule {R : L.SAlgebra}
    (F : L.CofreeRModuleFunctor R) (M : L.SModule) : Nonempty (L.CofreeRModule R M.obj) :=
  ⟨⟨F.functor.obj M, F.iso M, F.act_eq M⟩⟩

namespace LSmashStructure.SAlgebra

section
variable (R : L.SAlgebra)

/-- The identity cofibrant replacement of a cell S-algebra. -/
def CofibrantReplacement.ofIsCell {cell : L.SAlgebra → Prop} (h : cell R) :
    R.CofibrantReplacement cell where
  obj := R
  isCell := h
  hom := 𝟙 _
  hom_unit := Category.comp_id _
  hom_mul := by simp
  weq := isWeakEquivalence_id _

/-- Degenerate case: a cell S-algebra is its own cofibrant replacement, by the identity. Catches a
condition the identity fails (a non-identity or non-invertible `λ` required).
Catalogue: ht-con-cofibrant-replacement. -/
theorem CofibrantReplacement.nonempty_of_isCell {cell : L.SAlgebra → Prop} (h : cell R) :
    Nonempty (R.CofibrantReplacement cell) :=
  ⟨CofibrantReplacement.ofIsCell R h⟩

/-- Non-instance: with no cell S-algebras, no S-algebra has a cofibrant replacement. Catches a
dropped membership `ΛR ∈ cell`. Catalogue: ht-con-cofibrant-replacement. -/
theorem CofibrantReplacement.isEmpty_bot : IsEmpty (R.CofibrantReplacement fun _ => False) :=
  ⟨fun Λ => Λ.isCell⟩

/-- `λ : ΛR → R` becomes an isomorphism in the derived category `𝒟_S`. Catches a `λ` that is not
required to be a weak equivalence. Catalogue: ht-con-cofibrant-replacement. -/
theorem CofibrantReplacement.isIso_derived {cell : L.SAlgebra → Prop}
    (Λ : R.CofibrantReplacement cell) :
    IsIso (((SModule.weakEquivalences L).map (Quotient.functor (SModule.homotopyRel L))).Q.map
      ((Quotient.functor (SModule.homotopyRel L)).map
        (ObjectProperty.homMk Λ.hom : Λ.obj.carrier ⟶ R.carrier))) :=
  MorphismProperty.Q_inverts _ _ (MorphismProperty.map_mem_map _ _ _ Λ.weq)

/-- `λ` is multiplicative: it is a map of `ΛR`-modules `ΛR → λ^* R`. Catches a `λ` that is only a
map of spectra, with no multiplicativity law. Catalogue: ht-con-cofibrant-replacement. -/
theorem CofibrantReplacement.exists_hom_restrictScalars {cell : L.SAlgebra → Prop}
    (Λ : R.CofibrantReplacement cell) :
    ∃ f : L.selfRModule Λ.obj ⟶
        (restrictScalars Λ.hom Λ.hom_unit Λ.hom_mul).obj (L.selfRModule R), f.hom.hom = Λ.hom :=
  ⟨ObjectProperty.homMk ⟨Λ.hom, by
    change (L.smash.obj Λ.obj.carrier.obj).map Λ.hom ≫ (L.smash.map Λ.hom).app R.carrier.obj ≫
      R.mul = Λ.obj.mul ≫ Λ.hom
    rw [Λ.hom_mul, reassoc_of% ((L.smash.map Λ.hom).naturality Λ.hom)]⟩, rfl⟩

variable [HasCoequalizers 𝕃.Algebra]

/-- `η_#(M) = R ∧_{ΛR} ΓF_S(ΛR, M)` is computed on the cell approximation: its underlying
`𝕃`-spectrum is the relative smash product over `ΛR` of `R` and `ΓF_S(ΛR, M)`, and `γ` induces a
map of `R`-modules `R ∧_{ΛR} γ` to the point-set `R ∧_{ΛR} F_S(ΛR, M)`. Catches the point-set
value `R ∧_{ΛR} F_S(ΛR, M)` (no cell approximation) and the free module `R ∧_S ΓF_S(ΛR, M)`.
Catalogue: ht-def-coinduction-coextension-of-scalars. -/
theorem coextendScalars_obj_carrier {cell : L.SAlgebra → Prop} (Λ : R.CofibrantReplacement cell)
    (F : L.CofreeRModuleFunctor Λ.obj) (M : L.SModule)
    (Γ : Λ.obj.CellApprox (F.functor.obj M)) :
    (coextendScalars Λ F M Γ).obj.carrier =
        relSmash (rightModOfHom Λ.hom Λ.hom_unit Λ.hom_mul) Γ.obj ∧
      ∃ g : coextendScalars Λ F M Γ ⟶
          (extendScalars Λ.hom Λ.hom_unit Λ.hom_mul).obj (F.functor.obj M),
        relSmashπ (rightModOfHom Λ.hom Λ.hom_unit Λ.hom_mul) Γ.obj ≫ g.hom.hom =
          (L.smash.obj R.carrier.obj).map Γ.hom.hom.hom ≫
            relSmashπ (rightModOfHom Λ.hom Λ.hom_unit Λ.hom_mul) (F.functor.obj M) :=
  ⟨rfl, (extendScalars Λ.hom Λ.hom_unit Λ.hom_mul).map Γ.hom, coequalizer.π_desc _ _⟩

set_option hygiene false in
/-- `R` as a right module over itself, `rightModOfHom (𝟙 R)`. -/
local notation "𝟙ᵣ" => rightModOfHom (𝟙 R.carrier.obj) (Category.comp_id _) (by simp)

omit [HasCoequalizers 𝕃.Algebra] in
/-- A map `p` out of `R ∧ N` coequalizing `φ ∧ 1` and `(1 ∧ μ) ∘ α` satisfies
`p ∘ (η ∧ 1) ∘ λ⁻¹ ∘ μ = p`. -/
private theorem act_comp_unit_comp (N : R.Mod) [IsIso (L.unitMap.app N.obj.carrier)]
    {Z : 𝕃.Algebra} (p : (L.smash.obj R.carrier.obj).obj N.obj.carrier ⟶ Z)
    (hp : (L.smash.map ((L.smash.obj R.carrier.obj).map (𝟙 _) ≫ R.mul)).app N.obj.carrier ≫ p =
      ((L.assoc _ _ _).hom ≫ (L.smash.obj R.carrier.obj).map N.obj.act) ≫ p) :
    N.obj.act ≫ inv (L.unitMap.app N.obj.carrier) ≫ (L.smash.map R.unit).app _ ≫ p = p := by
  have : IsIso (L.unitMap.app R.carrier.obj) := R.carrier.property
  have : IsIso (L.unitMap.app ((L.smash.obj R.carrier.obj).obj N.obj.carrier)) := by
    rw [(Iso.eq_inv_comp _).2 (L.unitMap_assoc R.carrier.obj N.obj.carrier)]; infer_instance
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hp
  have hn : N.obj.act ≫ inv (L.unitMap.app N.obj.carrier) =
      inv (L.unitMap.app _) ≫ (L.smash.obj L.sphere).map N.obj.act := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact (L.unitMap.naturality N.obj.act).symm
  rw [reassoc_of% hn, (L.smash.map R.unit).naturality_assoc, IsIso.inv_comp_eq,
    ← cancel_epi (L.assoc L.sphere R.carrier.obj N.obj.carrier).hom,
    reassoc_of% (L.unitMap_assoc R.carrier.obj N.obj.carrier),
    ← reassoc_of% (L.assoc_naturality_left R.unit R.carrier.obj N.obj.carrier)]
  simp only [Category.assoc] at hp ⊢
  rw [← hp, ← NatTrans.comp_app_assoc, ← Functor.map_comp, R.unit_mul]

omit [HasCoequalizers 𝕃.Algebra] in
/-- For `p` out of `R ∧ N` and `d` with `d ∘ p = μ`, `d ∘ p ∘ (η ∧ 1) ∘ λ⁻¹ = 1`. -/
private theorem unit_comp_comp (N : R.Mod) [IsIso (L.unitMap.app N.obj.carrier)]
    {Z : 𝕃.Algebra} (p : (L.smash.obj R.carrier.obj).obj N.obj.carrier ⟶ Z)
    (d : Z ⟶ N.obj.carrier) (hpd : p ≫ d = N.obj.act) :
    (inv (L.unitMap.app N.obj.carrier) ≫ (L.smash.map R.unit).app _ ≫ p) ≫ d = 𝟙 _ := by
  rw [Category.assoc, Category.assoc, hpd, N.obj.act_unit, IsIso.inv_hom_id]

/-- `R ∧_R N ≅ N` for `R` a right module over itself, by `μ : R ∧ N → N` and
`N ≅ S ∧ N → R ∧ N`. -/
def relSmashUnitIso (N : R.Mod) : relSmash 𝟙ᵣ N ≅ N.obj.carrier :=
  have : IsIso (L.unitMap.app N.obj.carrier) := N.property
  have hd : (L.smash.map ((L.smash.obj R.carrier.obj).map (𝟙 _) ≫ R.mul)).app N.obj.carrier ≫
      N.obj.act =
        ((L.assoc _ _ _).hom ≫ (L.smash.obj R.carrier.obj).map N.obj.act) ≫ N.obj.act := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, N.obj.act_assoc, Category.assoc]
  { hom := coequalizer.desc N.obj.act hd
    inv := inv (L.unitMap.app N.obj.carrier) ≫ (L.smash.map R.unit).app _ ≫ relSmashπ 𝟙ᵣ N
    hom_inv_id := coequalizer.hom_ext ((coequalizer.π_desc_assoc _ _ _).trans
      ((act_comp_unit_comp R N (relSmashπ 𝟙ᵣ N) (coequalizer.condition _ _)).trans
        (Category.comp_id _).symm))
    inv_hom_id := unit_comp_comp R N (relSmashπ 𝟙ᵣ N) _ (coequalizer.π_desc _ _) }

omit [HasCoequalizers 𝕃.Algebra] in
/-- If `p : R ∧ N → X` carries `(φ ∧ 1) ∘ α⁻¹` to an action `a` of `R` on `X`, `R ∧ p` is
epi and `d ∘ p = μ`, then `d : X → N` is `R`-linear. -/
private theorem comm_of_comp (N : R.Mod) {X : 𝕃.Algebra}
    (p : (L.smash.obj R.carrier.obj).obj N.obj.carrier ⟶ X)
    (hp : Epi ((L.smash.obj R.carrier.obj).map p)) (a : (L.smash.obj R.carrier.obj).obj X ⟶ X)
    (d : X ⟶ N.obj.carrier) (hpd : p ≫ d = N.obj.act)
    (ha : (L.smash.obj R.carrier.obj).map p ≫ a =
      (L.assoc _ _ N.obj.carrier).inv ≫ (L.smash.map R.mul).app N.obj.carrier ≫ p) :
    (L.smash.obj R.carrier.obj).map d ≫ N.obj.act = a ≫ d := by
  rw [← cancel_epi ((L.smash.obj R.carrier.obj).map p), ← Functor.map_comp_assoc, hpd,
    reassoc_of% ha, hpd, N.obj.act_assoc, Iso.inv_hom_id_assoc]

omit [HasCoequalizers 𝕃.Algebra] in
/-- The inverse of an `R`-linear isomorphism is `R`-linear. -/
private theorem comm_inv {X Y : 𝕃.Algebra} (aX : (L.smash.obj R.carrier.obj).obj X ⟶ X)
    (aY : (L.smash.obj R.carrier.obj).obj Y ⟶ Y) (e : X ≅ Y)
    (h : (L.smash.obj R.carrier.obj).map e.hom ≫ aY = aX ≫ e.hom) :
    (L.smash.obj R.carrier.obj).map e.inv ≫ aX = aY ≫ e.inv := by
  rw [← cancel_mono e.hom, Category.assoc, Category.assoc, ← h, ← Functor.map_comp_assoc,
    e.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Extension of scalars along `𝟙 R` is the identity, `R ∧_R N ≅ N` as `R`-modules. -/
def extendScalarsIdIso (N : R.Mod) :
    (extendScalars (𝟙 R.carrier.obj) (Category.comp_id _) (by simp)).obj N ≅ N := by
  let c := (extendScalars (𝟙 R.carrier.obj) (Category.comp_id _) (by simp)).obj N
  let e : c.obj.carrier ≅ N.obj.carrier := relSmashUnitIso R N
  have hpd : relSmashπ 𝟙ᵣ N ≫ e.hom = N.obj.act := coequalizer.π_desc _ _
  have hcomm := comm_of_comp R N (relSmashπ 𝟙ᵣ N)
    (epi_smash_relSmashπ R.carrier.obj 𝟙ᵣ N) c.obj.act e.hom hpd
    (extendScalars_obj_act _ _ _ N)
  exact
    { hom := ObjectProperty.homMk ⟨e.hom, hcomm⟩
      inv := ObjectProperty.homMk ⟨e.inv, comm_inv R _ _ e hcomm⟩
      hom_inv_id := ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext e.hom_inv_id)
      inv_hom_id := ObjectProperty.hom_ext _
        (LSmashStructure.ModuleSpectrum.Hom.ext e.inv_hom_id) }

/-- Degenerate case: for a cell S-algebra and the identity replacement, `η_#(M) ≅ ΓF_S(R, M)` as
`R`-modules, the cell approximation of `F_S(R, M)`. Catches `λ_!` replaced by `R ∧_S −`, extension
along the wrong map, or the unapproximated `F_S(R, M)`.
Catalogue: ht-def-coinduction-coextension-of-scalars. -/
theorem coextendScalars_ofIsCell {cell : L.SAlgebra → Prop} (h : cell R)
    (F : L.CofreeRModuleFunctor R) (M : L.SModule)
    (Γ : R.CellApprox (F.functor.obj M)) :
    Nonempty (coextendScalars (CofibrantReplacement.ofIsCell R h) F M Γ ≅ Γ.obj) :=
  ⟨extendScalarsIdIso R Γ.obj⟩

end

variable {R : L.SAlgebra}

variable [HasCoequalizers 𝕃.Algebra]

/-- `M ∧_R N` is the quotient of `M ∧_𝕃 N` by the two actions of `R`: an epimorphism from
`M ∧_𝕃 N` coequalizing `ρ ∧ 1` and `(1 ∧ μ) ∘ α`. Catches `M ∧_𝕃 N` with no coequalizer.
Catalogue: ht-con-derived-tensor-product-relative-topological. -/
theorem relSmashSModule_quotient (M : R.RightMod) (N : R.Mod) :
    ∃ p : (L.smash.obj M.carrier).obj N.obj.carrier ⟶ (relSmashSModule M N).obj, Epi p ∧
      (L.smash.map M.ract).app N.obj.carrier ≫ p =
        ((L.assoc _ _ _).hom ≫ (L.smash.obj M.carrier).map N.obj.act) ≫ p :=
  ⟨relSmashπ M N, coequalizer.π_epi, coequalizer.condition _ _⟩

/-- The derived smash product is computed on the approximation: it is a quotient of `M ∧_𝕃 ΓN`.
Catches the underived `M ∧_R N`, and `M ∧_𝕃 ΓN` with no coequalizer.
Catalogue: ht-con-derived-tensor-product-relative-topological. -/
theorem derivedRelSmash_quotient (M : R.RightMod) {N : R.Mod} (Γ : R.CellApprox N) :
    ∃ p : (L.smash.obj M.carrier).obj Γ.obj.obj.carrier ⟶ (derivedRelSmash M Γ).obj, Epi p ∧
      (L.smash.map M.ract).app Γ.obj.obj.carrier ≫ p =
        ((L.assoc _ _ _).hom ≫ (L.smash.obj M.carrier).map Γ.obj.obj.act) ≫ p :=
  relSmashSModule_quotient M Γ.obj

/-- Degenerate case: for a cell module and the identity approximation, the derived smash product is
the underived `M ∧_R N`. Catches a construction that alters even cell modules (an extra cylinder or
replacement). Catalogue: ht-con-derived-tensor-product-relative-topological. -/
theorem derivedRelSmash_of_isCellRModule (M : R.RightMod) {N : R.Mod} (h : R.IsCellRModule N) :
    ∃ Γ : R.CellApprox N, derivedRelSmash M Γ = relSmashSModule M N :=
  ⟨⟨N, h, 𝟙 N, isWeakEquivalence_id _⟩, rfl⟩

end LSmashStructure.SAlgebra

namespace LSmashStructure.CommSAlgebra

variable {R : L.CommSAlgebra} [HasCoequalizers 𝕃.Algebra] {M : R.toSAlgebra.Mod}

/-- The first symmetric power of `M` is `M` itself. Catches `Mʲ` without orbits taken
wrongly or an off-by-one index. Catalogue: ht-def-symmetric-power. -/
theorem SmashPower.symmetricPower_one (P : SmashPower M)
    [HasColimit ((Action.functorCategoryEquivalence _ _).functor.obj (P.power 1))] :
    Nonempty (P.symmetricPower 1 ≅ M) :=
  have : Subsingleton (Equiv.Perm (Fin 1)) :=
    ⟨fun _ _ => Equiv.ext fun _ => Subsingleton.elim _ _⟩
  ⟨colimit.isoColimitCocone ⟨_, Action.isColimitOfSubsingleton (P.power 1)⟩ ≪≫
    P.powerOne⟩

/-- Degenerate case: the zeroth symmetric power of `M` is `R` (`M⁰ = R`, `Σ₀` trivial). Catches a
convention `M⁰ = M`, `0` or `S`. Catalogue: ht-def-symmetric-power. -/
theorem SmashPower.symmetricPower_zero (P : SmashPower M)
    [HasColimit ((Action.functorCategoryEquivalence _ _).functor.obj (P.power 0))] :
    Nonempty (P.symmetricPower 0 ≅ L.selfRModule R.toSAlgebra) :=
  have : Subsingleton (Equiv.Perm (Fin 0)) := ⟨fun _ _ => Equiv.ext fun i => i.elim0⟩
  ⟨colimit.isoColimitCocone ⟨_, Action.isColimitOfSubsingleton (P.power 0)⟩ ≪≫
    P.powerZero⟩

/-- `Mʲ/Σⱼ` is the orbit object: `Mʲ → Mʲ/Σⱼ` is `Σⱼ`-invariant, and every `Σⱼ`-invariant map of
`R`-modules out of `Mʲ` factors through it uniquely. Catches `Mʲ` itself (no orbits), or a limit
(fixed points) in place of the colimit. Catalogue: ht-def-symmetric-power. -/
theorem SmashPower.symmetricPower_isOrbit (P : SmashPower M) (j : ℕ)
    [HasColimit ((Action.functorCategoryEquivalence _ _).functor.obj (P.power j))] :
    ∃ q : (P.power j).V ⟶ P.symmetricPower j, (∀ σ, (P.power j).ρ σ ≫ q = q) ∧
      ∀ (Y : R.toSAlgebra.Mod) (g : (P.power j).V ⟶ Y), (∀ σ, (P.power j).ρ σ ≫ g = g) →
        ∃! h : P.symmetricPower j ⟶ Y, q ≫ h = g := by
  let F := (Action.functorCategoryEquivalence _ _).functor.obj (P.power j)
  refine ⟨colimit.ι F (SingleObj.star _), fun σ => colimit.w F
    (σ : SingleObj.star (Equiv.Perm (Fin j)) ⟶ SingleObj.star _), fun Y g hg => ?_⟩
  let c : Cocone F :=
    ⟨Y, { app := fun _ => g
          naturality := fun _ _ σ => by
            change (P.power j).ρ σ ≫ g = g ≫ 𝟙 _
            rw [Category.comp_id]; exact hg σ }⟩
  refine ⟨colimit.desc F c, colimit.ι_desc c _, fun h hh => colimit.hom_ext fun _ => ?_⟩
  rw [colimit.ι_desc]; exact hh

/-- The map `M ∧_𝕃 M → M ∧_R M¹ ≅ M²` (by `M ≅ M¹`). -/
def SmashPower.smashToPowerTwo (P : SmashPower M) :
    (L.smash.obj P.right.carrier).obj P.right.carrier ⟶ (P.power 2).V.obj.carrier :=
  (L.smash.obj P.right.carrier).map (P.rightIso.hom ≫ P.powerOne.inv.hom.hom) ≫
    SAlgebra.relSmashπ P.right _ ≫ (P.powerSucc 0).inv

/-- `M ∧_𝕃 M → M²` is an epimorphism. -/
theorem SmashPower.epi_smashToPowerTwo (P : SmashPower M) : Epi P.smashToPowerTwo := by
  have : IsIso P.powerOne.inv.hom.hom :=
    ⟨P.powerOne.hom.hom.hom, congrArg (fun f => f.hom.hom) P.powerOne.inv_hom_id,
      congrArg (fun f => f.hom.hom) P.powerOne.hom_inv_id⟩
  have : Epi (SAlgebra.relSmashπ P.right (P.power 1).V) := coequalizer.π_epi
  unfold SmashPower.smashToPowerTwo
  infer_instance

/-- `(0 1)` acts on `M²` as the twist of `M ∧_R M`: it is the one endomorphism `g` of `M²` with
`g ∘ p = p ∘ τ`, `p : M ∧_𝕃 M → M²`. Catches the trivial `Σ₂`-action on `M²` (fails unless
`p ∘ τ = p`). Catalogue: ht-def-symmetric-power. -/
theorem SmashPower.smashToPowerTwo_comp_eq_iff (P : SmashPower M)
    (g : (P.power 2).V.obj.carrier ⟶ (P.power 2).V.obj.carrier) :
    P.smashToPowerTwo ≫ g = (L.braid _ _).hom ≫ P.smashToPowerTwo ↔
      g = (InducedCategory.Hom.hom ((P.power 2).ρ (Equiv.swap 0 1))).hom := by
  have := P.epi_smashToPowerTwo
  have hs : P.smashToPowerTwo ≫ (InducedCategory.Hom.hom ((P.power 2).ρ (Equiv.swap 0 1))).hom =
      (L.braid _ _).hom ≫ P.smashToPowerTwo := by
    simp only [SmashPower.smashToPowerTwo, Category.assoc]; exact P.powerTwo_swap
  refine ⟨fun hg => ?_, fun hg => hg ▸ hs⟩
  rw [← cancel_epi P.smashToPowerTwo, hg, hs]

/-- `Sym² M` is the coequaliser of the twist and the identity: `M² → Sym² M` identifies `x ∧ y`
with `y ∧ x`, and every map of `R`-modules out of `M²` that does factors uniquely through it.
Catches a `Σ₂`-action on `M²` other than the twist. Catalogue: ht-def-symmetric-power. -/
theorem SmashPower.symmetricPower_two_isCoequalizer (P : SmashPower M)
    [HasColimit ((Action.functorCategoryEquivalence _ _).functor.obj (P.power 2))] :
    ∃ q : (P.power 2).V ⟶ P.symmetricPower 2,
      (L.braid _ _).hom ≫ P.smashToPowerTwo ≫ q.hom.hom = P.smashToPowerTwo ≫ q.hom.hom ∧
      ∀ (Y : R.toSAlgebra.Mod) (g : (P.power 2).V ⟶ Y),
        (L.braid _ _).hom ≫ P.smashToPowerTwo ≫ g.hom.hom = P.smashToPowerTwo ≫ g.hom.hom →
          ∃! h : P.symmetricPower 2 ⟶ Y, q ≫ h = g := by
  have := P.epi_smashToPowerTwo
  have hs := (P.smashToPowerTwo_comp_eq_iff _).2 rfl
  have key : ∀ {Y : R.toSAlgebra.Mod} (g : (P.power 2).V ⟶ Y),
      (L.braid _ _).hom ≫ P.smashToPowerTwo ≫ g.hom.hom = P.smashToPowerTwo ≫ g.hom.hom ↔
        ∀ σ, (P.power 2).ρ σ ≫ g = g := by
    intro Y g
    constructor
    · intro hg σ
      have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
      rcases hσ with rfl | rfl
      · rw [map_one]; exact Category.id_comp g
      · refine ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext ?_)
        change (InducedCategory.Hom.hom ((P.power 2).ρ (Equiv.swap 0 1))).hom ≫ g.hom.hom =
          g.hom.hom
        rw [← cancel_epi P.smashToPowerTwo, reassoc_of% hs, hg]
    · intro hg
      have h := congrArg (fun f => f.hom.hom) (hg (Equiv.swap 0 1))
      change (InducedCategory.Hom.hom ((P.power 2).ρ (Equiv.swap 0 1))).hom ≫ g.hom.hom =
        g.hom.hom at h
      rw [← reassoc_of% hs, h]
  obtain ⟨q, hq, hu⟩ := P.symmetricPower_isOrbit 2
  exact ⟨q, (key q).2 hq, fun Y g hg => hu Y g ((key g).1 hg)⟩

/-- `ε` is invariant under the diagonal action: `ε(e, σx) = ε(σ⁻¹e, x)`. Catches `Σⱼ` acting on
`EΣⱼ` only, which gives `(EΣⱼ/Σⱼ)₊ ∧ Mʲ`. Catalogue: ht-def-extended-power. -/
theorem SmashPower.ExtendedPower.unit_smul {P : SmashPower M} {j : ℕ}
    [TopologicalSpace (Equiv.Perm (Fin j))] [DiscreteTopology (Equiv.Perm (Fin j))]
    {E : UniversalPrincipalBundle (Equiv.Perm (Fin j))} (D : P.ExtendedPower j E)
    (σ : Equiv.Perm (Fin j)) (e : E.E) (V : 𝕌) (x) :
    D.unit.map V (e, (InducedCategory.Hom.hom ((P.power j).ρ σ)).hom.f.hom.map V x) =
      D.unit.map V (σ⁻¹ • e, x) := by
  have h := D.unit_invariant σ (σ⁻¹ • e) V x
  rwa [smul_inv_smul] at h

/-- `D_j M` is determined by its universal property: between two extended powers of the same
data there is a unique map compatible with `ε`. Catches a factorisation that exists but is not
unique (an arbitrary module receiving an invariant map). Catalogue: ht-def-extended-power. -/
theorem SmashPower.ExtendedPower.existsUnique_hom {P : SmashPower M} {j : ℕ}
    [TopologicalSpace (Equiv.Perm (Fin j))] [DiscreteTopology (Equiv.Perm (Fin j))]
    {E : UniversalPrincipalBundle (Equiv.Perm (Fin j))} (D D' : P.ExtendedPower j E) :
    ∃! φ : D.obj ⟶ D'.obj, ∀ V e x,
      φ.hom.hom.f.hom.map V (D.unit.map V (e, x)) = D'.unit.map V (e, x) :=
  D.universal D'.obj D'.unit D'.unit_slice D'.unit_invariant

/-- For the one-point `EΣ₁`, the first extended power is `M`, `D₁ M ≅ M`. Catches a
non-unique factorisation, or a carrier not generated by `ε`. Catalogue: ht-def-extended-power. -/
theorem SmashPower.ExtendedPower.nonempty_iso_one {P : SmashPower M}
    [TopologicalSpace (Equiv.Perm (Fin 1))] [DiscreteTopology (Equiv.Perm (Fin 1))]
    {E : UniversalPrincipalBundle (Equiv.Perm (Fin 1))} [Subsingleton E.E]
    (D : P.ExtendedPower 1 E) : Nonempty (D.obj ≅ M) := by
  have hρ : ∀ σ : Equiv.Perm (Fin 1), (P.power 1).ρ σ = 𝟙 _ := fun σ => by
    rw [Subsingleton.elim σ 1, map_one]; rfl
  let pr : TensorHom E.E (P.power 1).V.obj.carrier.A.obj (P.power 1).V.obj.carrier.A.obj :=
    ⟨fun _ => ContinuousMap.snd, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  obtain ⟨φ, hφ, -⟩ := D.universal (P.power 1).V pr (fun _ => ⟨𝟙 _, rfl⟩)
    (fun σ e V x => by rw [hρ σ]; rfl)
  let e₀ : E.E := (ContractibleSpace.hequiv_unit E.E).some.invFun ()
  obtain ⟨ψ, hψ⟩ := D.unit_slice e₀
  obtain ⟨_, -, huniq⟩ := D.universal D.obj D.unit D.unit_slice D.unit_invariant
  refine ⟨Iso.mk φ ψ ?_ ?_ ≪≫ P.powerOne⟩
  · refine (huniq _ fun V e x => ?_).trans (huniq _ fun V e x => rfl).symm
    change ψ.hom.hom.f.hom.map V (φ.hom.hom.f.hom.map V (D.unit.map V (e, x))) = _
    rw [hφ, hψ, Subsingleton.elim e e₀]
    rfl
  · refine ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext
      (Monad.Algebra.Hom.ext (ObjectProperty.hom_ext _ (Prespectrum.Hom.ext
        (funext fun V => ContinuousMap.ext fun x => ?_)))))
    change φ.hom.hom.f.hom.map V (ψ.hom.hom.f.hom.map V x) = x
    rw [hψ]
    exact hφ V e₀ x

end LSmashStructure.CommSAlgebra

end CoordinateFree

end
end
