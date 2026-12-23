import Canon.AlgebraicTopology.Spectrum.SModule.RelativeSmash
import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule.Sanity
import Canon.Lemmas.StableHomotopy.BasedSetRightModule
import Canon.Lemmas.StableHomotopy.SphereBraidUnit
import Canon.Lemmas.FoundationalLemmas.RelativeSmash.Existence
import Canon.Lemmas.FoundationalLemmas.RelativeSmash.FreeModule
import Canon.Lemmas.FoundationalLemmas.RelativeSmash.NonSplitExample
import Canon.Lemmas.FoundationalLemmas.RelativeSmash.TorsionExample
import Canon.Lemmas.FoundationalLemmas.RelativeSmash.UnitLaws

/-!
# Tests for the relative smash product of modules over an S-algebra

* The universal property in terms of maps of `𝕃`-spectra: a map from `M ∧_S N` to an S-module
  with the same composite with the two maps factors through the quotient map in exactly one way,
  and an S-module with such a universal map is a relative smash product.
* A relative smash product is determined by its modules: two of them are isomorphic by exactly
  one isomorphism compatible with the quotient maps.
* Functoriality: a map of left modules `N → N'`, or of right modules `M → M'`, induces exactly
  one map between relative smash products that is compatible with the quotient maps.
* Over an algebra with invertible unit, such as the sphere, the relative smash product is
  `M ∧_S N`, and `M ∧_R R` is `M`.
* A free module: `M ∧_R (R ∧_S X)` is `M ∧_S X`, by the action of `R` on `M`.
* The unit law: for a left `R`-module `N` the action `R ∧_S N → N` is a relative smash product of
  `R` and `N` over `R`, so `R ∧_R N` is `N`.
* Where `𝕃`-spectra have coequalizers, the coequalizer `relSmash M N` of `𝕃`-spectra with its
  quotient map `relSmashπ M N` is a relative smash product, and it is every one of them up to
  a unique isomorphism.
* In the model of based sets there is a relative smash product that is not a split coequalizer.
* In the model of based sets `ℤ/2 ∧_ℤ ℤ/3` is a point, though `ℤ/2 ∧_S ℤ/3` is not.
* In the model of based sets, over the integers: `ℤ ∧_ℤ ℤ` is `ℤ` with quotient map
  `(a, b) ↦ ab`; the quotient map identifies `(a, b)` with `(1, ab)` and nothing more. Something
  else: `ℤ ∧_S ℤ` with its identity map, and a one-point S-module, are not relative smash
  products of `ℤ` and `ℤ` over `ℤ`.
-/

namespace CoordinateFree.RelativeSmashSanity

universe u v

open CategoryTheory Limits LSmashStructure LSmashStructure.SAlgebra

section General

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra}

/-- The two maps `M ∧_S R ∧_S N ⇉ M ∧_S N` of S-modules are `μ ∧ id_N` and `id_M ∧ ν` after the
associativity isomorphism, as maps of `𝕃`-spectra; the S-modules are the smash products. -/
theorem smashAct_hom (M : R.RightMod) (N : R.Mod) :
    (smashSModule M N).obj = (L.smash.obj M.carrier).obj N.obj.carrier ∧
      (smashActLeft M N).hom = (L.smash.map M.ract).app N.obj.carrier ∧
        (smashActRight M N).hom = (L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
          (L.smash.obj M.carrier).map N.obj.act :=
  ⟨rfl, rfl, rfl⟩

/-- The second of the two maps is `id_M ∧ ν` after the associativity isomorphism. -/
theorem smashActRight_hom (M : R.RightMod) (N : R.Mod) :
    (smashActRight M N).hom = (L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
      (L.smash.obj M.carrier).map N.obj.act :=
  rfl

/-- The S-module `M ∧_S N` is the smash product `LSmashStructure.SModule.smash` of the S-modules
of `M` and of `N`, and `M ∧_S R ∧_S N` is that of `M ∧_S R` and `N`. -/
theorem smashSModule_eq (M : R.RightMod) (N : R.Mod) :
    smashSModule M N = SModule.smash L ⟨M.carrier, M.isSModule⟩ ((Mod.forget R).obj N) ∧
      smashSModule₃ M N = SModule.smash L (SModule.smash L ⟨M.carrier, M.isSModule⟩ R.carrier)
        ((Mod.forget R).obj N) :=
  ⟨rfl, rfl⟩

/-- The quotient map has the same composite with `μ ∧ id_N` and with `id_M ∧ ν`, as maps of
`𝕃`-spectra. -/
theorem π_condition {M : R.RightMod} {N : R.Mod} (P : RelativeSmash M N) :
    (L.smash.map M.ract).app N.obj.carrier ≫ P.π.hom =
      (L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
        (L.smash.obj M.carrier).map N.obj.act ≫ P.π.hom :=
  (congrArg (fun φ => φ.hom) P.condition).trans (Category.assoc _ _ _)

/-- **The universal property.** Every map of `𝕃`-spectra from `M ∧_S N` to an S-module that has
the same composite with `μ ∧ id_N` and with `id_M ∧ ν` factors through the quotient map in
exactly one way. -/
theorem existsUnique_desc {M : R.RightMod} {N : R.Mod} (P : RelativeSmash M N) (Z : L.SModule)
    (f : (L.smash.obj M.carrier).obj N.obj.carrier ⟶ Z.obj)
    (hf : (L.smash.map M.ract).app N.obj.carrier ≫ f =
      (L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
        (L.smash.obj M.carrier).map N.obj.act ≫ f) :
    ∃! g : P.obj.obj ⟶ Z.obj, P.π.hom ≫ g = f := by
  obtain ⟨d, hd, hu⟩ := Cofork.IsColimit.existsUnique P.isColimit
    (ObjectProperty.homMk f : smashSModule M N ⟶ Z)
    (ObjectProperty.hom_ext _ (hf.trans (Category.assoc _ _ _).symm))
  exact ⟨d.hom, congrArg (fun φ => φ.hom) hd, fun g hg =>
    congrArg (fun φ => φ.hom) (hu (ObjectProperty.homMk g) (ObjectProperty.hom_ext _ hg))⟩

/-- The universal property among S-modules: a map out of `M ∧_S N` that has the same composite
with the two maps factors through the quotient map in exactly one way. -/
theorem existsUnique_desc_smashAct {M : R.RightMod} {N : R.Mod} (P : RelativeSmash M N)
    (Z : L.SModule) (f : smashSModule M N ⟶ Z)
    (hf : smashActLeft M N ≫ f = smashActRight M N ≫ f) : ∃! g : P.obj ⟶ Z, P.π ≫ g = f :=
  Cofork.IsColimit.existsUnique P.isColimit f hf

/-- **From the universal property.** An S-module with a map of `𝕃`-spectra from `M ∧_S N` that
has the same composite with `μ ∧ id_N` and with `id_M ∧ ν`, and through which every such map to
an S-module factors in exactly one way, is a relative smash product. -/
noncomputable def ofExistsUnique {M : R.RightMod} {N : R.Mod} (obj : L.SModule)
    (π : (L.smash.obj M.carrier).obj N.obj.carrier ⟶ obj.obj)
    (condition : (L.smash.map M.ract).app N.obj.carrier ≫ π =
      (L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
        (L.smash.obj M.carrier).map N.obj.act ≫ π)
    (h : ∀ (Z : L.SModule) (f : (L.smash.obj M.carrier).obj N.obj.carrier ⟶ Z.obj),
      (L.smash.map M.ract).app N.obj.carrier ≫ f =
          (L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
            (L.smash.obj M.carrier).map N.obj.act ≫ f →
        ∃! g : obj.obj ⟶ Z.obj, π ≫ g = f) : RelativeSmash M N where
  obj := obj
  π := ObjectProperty.homMk π
  condition := ObjectProperty.hom_ext _ (condition.trans (Category.assoc _ _ _).symm)
  isColimit := Cofork.IsColimit.mk' _ fun s =>
    have h' := h s.pt s.π.hom
      ((congrArg (fun φ => φ.hom) s.condition).trans (Category.assoc _ _ _))
    ⟨ObjectProperty.homMk h'.exists.choose, ObjectProperty.hom_ext _ h'.exists.choose_spec,
      fun hm => ObjectProperty.hom_ext _
        (h'.unique (congrArg (fun φ => φ.hom) hm) h'.exists.choose_spec)⟩

/-- Two maps from a relative smash product to an S-module are equal once their composites with
the quotient map are. -/
theorem hom_ext {M : R.RightMod} {N : R.Mod} (P : RelativeSmash M N) {Z : L.SModule}
    {g₁ g₂ : P.obj.obj ⟶ Z.obj} (h : P.π.hom ≫ g₁ = P.π.hom ≫ g₂) : g₁ = g₂ := by
  obtain ⟨g, -, hu⟩ := existsUnique_desc P Z (P.π.hom ≫ g₁) (by rw [reassoc_of% (π_condition P)])
  exact (hu g₁ rfl).trans (hu g₂ h.symm).symm

/-- **Uniqueness.** Two relative smash products of the same modules are isomorphic by exactly one
isomorphism that takes one quotient map to the other. -/
theorem existsUnique_iso {M : R.RightMod} {N : R.Mod} (P Q : RelativeSmash M N) :
    ∃! e : P.obj.obj ≅ Q.obj.obj, P.π.hom ≫ e.hom = Q.π.hom := by
  obtain ⟨a, ha, -⟩ := existsUnique_desc P Q.obj Q.π.hom (π_condition Q)
  obtain ⟨b, hb, -⟩ := existsUnique_desc Q P.obj P.π.hom (π_condition P)
  refine ⟨⟨a, b, hom_ext P ?_, hom_ext Q ?_⟩, ha,
    fun e he => Iso.ext (hom_ext P (he.trans ha.symm))⟩
  · rw [reassoc_of% ha, hb, Category.comp_id]
  · rw [reassoc_of% hb, ha, Category.comp_id]

/-- **Functoriality.** A map `f : N → N'` of left `R`-modules induces exactly one map
`M ∧_R N → M ∧_R N'` whose composite with the quotient map is `M ∧ f` followed by the quotient
map. -/
theorem existsUnique_map {M : R.RightMod} {N N' : R.Mod} (P : RelativeSmash M N)
    (Q : RelativeSmash M N') (f : N ⟶ N') :
    ∃! g : P.obj.obj ⟶ Q.obj.obj,
      P.π.hom ≫ g = (L.smash.obj M.carrier).map f.hom.hom ≫ Q.π.hom := by
  refine existsUnique_desc P Q.obj _ ?_
  rw [← reassoc_of% ((L.smash.map M.ract).naturality f.hom.hom), π_condition Q,
    reassoc_of% (L.assoc_naturality_right M.carrier R.carrier.obj f.hom.hom),
    ← Functor.map_comp_assoc, f.hom.comm, Functor.map_comp_assoc]

/-- **The action is a split coequalizer.** For a left `R`-module `N` with action
`ν : R ∧_S N → N`, every map out of `R ∧_S N` that has the same composite with `φ ∧ 1` and with
`(1 ∧ ν) ∘ α` factors through `ν` in exactly one way: `ν` is split by `N ≅ S ∧_S N → R ∧_S N`. -/
theorem existsUnique_act_comp_eq (N : R.Mod) {Z : 𝕃.Algebra}
    (f : (L.smash.obj R.carrier.obj).obj N.obj.carrier ⟶ Z)
    (hf : (L.smash.map R.mul).app N.obj.carrier ≫ f =
      (L.assoc R.carrier.obj R.carrier.obj N.obj.carrier).hom ≫
        (L.smash.obj R.carrier.obj).map N.obj.act ≫ f) :
    ∃! g : N.obj.carrier ⟶ Z, N.obj.act ≫ g = f := by
  have hN : IsIso (L.unitMap.app N.obj.carrier) := N.property
  have hRN : IsIso (L.unitMap.app ((L.smash.obj R.carrier.obj).obj N.obj.carrier)) :=
    L.isSModule_smash R.carrier.property _
  let s : N.obj.carrier ⟶ (L.smash.obj R.carrier.obj).obj N.obj.carrier :=
    inv (L.unitMap.app N.obj.carrier) ≫ (L.smash.map R.unit).app N.obj.carrier
  let t : (L.smash.obj R.carrier.obj).obj N.obj.carrier ⟶
      (L.smash.obj ((L.smash.obj R.carrier.obj).obj R.carrier.obj)).obj N.obj.carrier :=
    inv (L.unitMap.app ((L.smash.obj R.carrier.obj).obj N.obj.carrier)) ≫
      (L.assoc L.sphere R.carrier.obj N.obj.carrier).inv ≫
        (L.smash.map ((L.smash.map R.unit).app R.carrier.obj)).app N.obj.carrier
  have hs : s ≫ N.obj.act = 𝟙 _ := by
    simp only [s, Category.assoc, N.obj.act_unit, IsIso.inv_hom_id]
  have ht1 : t ≫ (L.smash.map R.mul).app N.obj.carrier = 𝟙 _ := by
    simp only [t, Category.assoc]
    rw [← NatTrans.comp_app, ← Functor.map_comp, R.unit_mul, ← L.unitMap_assoc,
      Iso.inv_hom_id_assoc, IsIso.inv_hom_id]
  have hl : inv (L.unitMap.app ((L.smash.obj R.carrier.obj).obj N.obj.carrier)) ≫
      (L.smash.obj L.sphere).map N.obj.act = N.obj.act ≫ inv (L.unitMap.app N.obj.carrier) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact L.unitMap.naturality N.obj.act
  have ht2 : t ≫ (L.assoc R.carrier.obj R.carrier.obj N.obj.carrier).hom ≫
      (L.smash.obj R.carrier.obj).map N.obj.act = N.obj.act ≫ s := by
    simp only [t, s, Category.assoc]
    rw [reassoc_of% (L.assoc_naturality_left R.unit R.carrier.obj N.obj.carrier),
      Iso.inv_hom_id_assoc, ← (L.smash.map R.unit).naturality, reassoc_of% hl]
  refine ⟨s ≫ f, ?_, fun g hg => ?_⟩
  · change N.obj.act ≫ s ≫ f = f
    rw [← reassoc_of% ht2, ← hf, reassoc_of% ht1]
  · change N.obj.act ≫ g = f at hg
    rw [← hg, reassoc_of% hs]

/-- Among S-modules, a map out of `R ∧_S N` that has the same composite with the two maps factors
through the action of `R` on `N` in exactly one way. -/
theorem existsUnique_act_comp_eq_smashAct (N : R.Mod) (Z : L.SModule)
    (f : smashSModule R.selfRightMod N ⟶ Z)
    (hf : smashActLeft R.selfRightMod N ≫ f = smashActRight R.selfRightMod N ≫ f) :
    ∃! g : N.obj.carrier ⟶ Z.obj, N.obj.act ≫ g = f.hom :=
  existsUnique_act_comp_eq N f.hom
    ((congrArg (fun φ => φ.hom) hf).trans (Category.assoc _ _ _))

/-- **The unit law, `R ∧_R N = N`.** For a left `R`-module `N` with action `ν : R ∧_S N → N`, the
S-module `N` with `ν` as quotient map is a relative smash product of `R`, a right module over
itself, and `N`. -/
noncomputable def unitRelativeSmash (N : R.Mod) : RelativeSmash R.selfRightMod N :=
  ofExistsUnique ⟨N.obj.carrier, N.property⟩ N.obj.act N.obj.act_assoc
    fun _ f hf => existsUnique_act_comp_eq N f hf

/-- The quotient map of the unit relative smash product is the action. -/
theorem unitRelativeSmash_π (N : R.Mod) : (unitRelativeSmash N).π.hom = N.obj.act := rfl

/-- The S-module of the unit relative smash product is the S-module of `N`. -/
theorem unitRelativeSmash_obj (N : R.Mod) :
    (unitRelativeSmash N).obj = (Mod.forget R).obj N := rfl

/-- **`R ∧_R N ≅ N`.** Every relative smash product of `R` and a left `R`-module `N` over `R` is
isomorphic to `N`, by exactly one isomorphism taking its quotient map to the action of `R`
on `N`. -/
theorem existsUnique_iso_unit (N : R.Mod) (P : RelativeSmash R.selfRightMod N) :
    ∃! e : P.obj.obj ≅ N.obj.carrier, P.π.hom ≫ e.hom = N.obj.act :=
  existsUnique_iso P (unitRelativeSmash N)

/-- **Free modules.** For an S-module `X`, every relative smash product of a right module `M` and
the free left module `R ∧_S X` is `M ∧_S X`, by exactly one isomorphism taking its quotient map to
the action of `R` on `M`. -/
theorem existsUnique_iso_free (M : R.RightMod) (X : L.SModule)
    (P : RelativeSmash M (L.smashRModule R X.obj)) :
    ∃! e : P.obj.obj ≅ (L.smash.obj M.carrier).obj X.obj,
      P.π.hom ≫ e.hom = (L.assoc M.carrier R.carrier.obj X.obj).inv ≫
        (L.smash.map M.ract).app X.obj := by
  obtain ⟨Q, e, he⟩ := FoundationalLemmas.RelativeSmash.exists_relativeSmash_smashRModule M X
  obtain ⟨a, ha, hu⟩ := existsUnique_iso P Q
  refine ⟨a ≪≫ e, ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.hom) ha)).trans he,
    fun b hb => ?_⟩
  have hba : b ≪≫ e.symm = a := hu _ <| by
    change P.π.hom ≫ b.hom ≫ e.inv = Q.π.hom
    rw [← Category.assoc, hb]
    exact (Iso.comp_inv_eq e).2 he.symm
  rw [← hba]
  exact Iso.ext (by simp)

/-- **The right unit law, `M ∧_R R = M`.** Every relative smash product of a right module `M` and
`R` over `R` is `M`, by exactly one isomorphism taking its quotient map to the action on `M`. -/
theorem existsUnique_iso_rightUnit (M : R.RightMod) (P : RelativeSmash M (L.selfRModule R)) :
    ∃! e : P.obj.obj ≅ M.carrier, P.π.hom ≫ e.hom = M.ract := by
  obtain ⟨Q, e, he⟩ := FoundationalLemmas.RelativeSmash.exists_relativeSmash_selfRModule M
  obtain ⟨a, ha, hu⟩ := existsUnique_iso P Q
  refine ⟨a ≪≫ e, ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.hom) ha)).trans he,
    fun b hb => ?_⟩
  rw [← hu (b ≪≫ e.symm) (by
    change P.π.hom ≫ b.hom ≫ e.inv = Q.π.hom
    rw [← Category.assoc, hb]
    exact (Iso.comp_inv_eq e).2 he.symm)]
  exact Iso.ext (by simp)

/-- **Over the sphere, `M ∧_R N = M ∧_S N`.** When the unit `S → R` is an isomorphism, the
quotient map of a relative smash product over `R` is an isomorphism. -/
theorem isIso_π_of_isIso_unit [IsIso R.unit] {M : R.RightMod} {N : R.Mod}
    (P : RelativeSmash M N) : IsIso P.π.hom :=
  FoundationalLemmas.RelativeSmash.isIso_π_of_isIso_unit P

/-- **Functoriality in the right module.** A map `f : M → M'` that commutes with the actions
induces exactly one map `M ∧_R N → M' ∧_R N` whose composite with the quotient map is `f ∧ N`
followed by the quotient map. -/
theorem existsUnique_map_left {M M' : R.RightMod} {N : R.Mod} (P : RelativeSmash M N)
    (Q : RelativeSmash M' N) (f : M.carrier ⟶ M'.carrier)
    (hf : M.ract ≫ f = (L.smash.map f).app R.carrier.obj ≫ M'.ract) :
    ∃! g : P.obj ⟶ Q.obj, P.π.hom ≫ g.hom = (L.smash.map f).app N.obj.carrier ≫ Q.π.hom :=
  FoundationalLemmas.RelativeSmash.existsUnique_map_left P Q f hf

section Coequalizers

variable [HasCoequalizers 𝕃.Algebra]

/-- **Link with the coequalizer of `𝕃`-spectra.** Where `𝕃`-spectra have coequalizers, the
coequalizer `relSmash M N` with its quotient map `relSmashπ M N` is a relative smash product: it
is an S-module, and a coequalizer among S-modules. -/
noncomputable def ofCoequalizer (M : R.RightMod) (N : R.Mod) : RelativeSmash M N :=
  ofExistsUnique ⟨relSmash M N, isSModule_relSmash_rightMod M N⟩ (relSmashπ M N)
    ((coequalizer.condition _ _).trans (Category.assoc _ _ _))
    fun _ f hf =>
      ⟨coequalizer.desc f (hf.trans (Category.assoc _ _ _).symm), coequalizer.π_desc _ _,
        fun _ hg => coequalizer.hom_ext (hg.trans (coequalizer.π_desc _ _).symm)⟩

/-- The quotient map of `ofCoequalizer M N` is `relSmashπ M N`. -/
theorem ofCoequalizer_π (M : R.RightMod) (N : R.Mod) :
    (ofCoequalizer M N).π.hom = relSmashπ M N := rfl

/-- **Existence.** Where `𝕃`-spectra have coequalizers, every right and every left module have
a relative smash product. -/
theorem nonempty_relativeSmash (M : R.RightMod) (N : R.Mod) : Nonempty (RelativeSmash M N) :=
  ⟨ofCoequalizer M N⟩

/-- **The notion of the library.** Every relative smash product of `M` and `N` is the coequalizer
`relSmash M N` of `𝕃`-spectra, by exactly one isomorphism taking `relSmashπ M N` to its quotient
map. -/
theorem existsUnique_iso_relSmash {M : R.RightMod} {N : R.Mod} (P : RelativeSmash M N) :
    ∃! e : relSmash M N ≅ P.obj.obj, relSmashπ M N ≫ e.hom = P.π.hom :=
  existsUnique_iso (ofCoequalizer M N) P

end Coequalizers

end General

section BasedSets

open BasedSetModel

/-- **The integers.** In the model of based sets, `ℤ ∧_ℤ ℤ` exists. -/
theorem nonempty_relativeSmash_int : Nonempty (RelativeSmash intRight intLeft) :=
  ⟨unitRelativeSmash intLeft⟩

/-- **`ℤ ∧_ℤ ℤ = ℤ`.** In the model of based sets every relative smash product of `ℤ` and `ℤ` over
`ℤ` is the based set `ℤ`, by exactly one isomorphism taking its quotient map to the product
`(a, b) ↦ ab`. -/
theorem existsUnique_iso_int (P : RelativeSmash intRight intLeft) :
    ∃! e : P.obj.obj ≅ intAlg, P.π.hom ≫ e.hom = intMul :=
  existsUnique_iso_unit intLeft P

/-- The quotient map `ℤ ∧ ℤ → ℤ ∧_ℤ ℤ` identifies `(a, b)` with `(1, ab)`. -/
theorem π_eq_π_one_mul (P : RelativeSmash intRight intLeft) (a b : Pt intAlg) :
    fn P.π.hom (some (a, b)) = fn P.π.hom (some (intOne, ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩)) :=
  fn_eq_fn_one_mul P.π.hom (π_condition P) a b

/-- The quotient map `ℤ ∧ ℤ → ℤ ∧_ℤ ℤ` identifies `(2, 1)` with `(1, 2)`. -/
theorem π_two_one (P : RelativeSmash intRight intLeft) :
    fn P.π.hom (some (intTwo, intOne)) = fn P.π.hom (some (intOne, intTwo)) :=
  (π_eq_π_one_mul P intTwo intOne).trans
    (congrArg (fun x : Pt intAlg => fn P.π.hom (some (intOne, x))) (Subtype.ext (mul_one (2 : ℤ))))

/-- The quotient map `ℤ ∧ ℤ → ℤ ∧_ℤ ℤ` identifies nothing more: it is injective on the points
`(1, a)`. -/
theorem π_one_injective (P : RelativeSmash intRight intLeft) (a b : Pt intAlg)
    (h : fn P.π.hom (some (intOne, a)) = fn P.π.hom (some (intOne, b))) : a = b := by
  obtain ⟨g, hg, -⟩ := existsUnique_desc P ⟨intAlg, isSModule intAlg⟩ intMul intSAlgebra.mul_assoc
  have key : ∀ c : Pt intAlg, fn g (fn P.π.hom (some (intOne, c))) = c.1 := fun c => by
    have h1 : fn (P.π.hom ≫ g) (some (intOne, c)) = fn intMul (some (intOne, c)) := by
      rw [hg]
      rfl
    exact h1.trans (one_mul c.1)
  exact Subtype.ext ((key a).symm.trans ((congrArg (fn g) h).trans (key b)))

/-- Separation: the quotient map `ℤ ∧ ℤ → ℤ ∧_ℤ ℤ` is not constant, the classes of `(1, 1)` and
`(1, 2)` differ. -/
theorem π_one_one_ne_π_one_two (P : RelativeSmash intRight intLeft) :
    fn P.π.hom (some (intOne, intOne)) ≠ fn P.π.hom (some (intOne, intTwo)) := fun h =>
  absurd (congrArg Subtype.val (π_one_injective P _ _ h)) (by decide)

/-- **Not the smash product over `S`.** The quotient map `ℤ ∧_S ℤ → ℤ ∧_ℤ ℤ` is not an
isomorphism, so `ℤ ∧_S ℤ` with its identity map is not a relative smash product over `ℤ`. -/
theorem not_isIso_π_int (P : RelativeSmash intRight intLeft) : ¬ IsIso P.π.hom := by
  intro hiso
  have key : ∀ x, fn (inv P.π.hom) (fn P.π.hom x) = x := fun x =>
    congrArg (fun φ => fn φ x) (IsIso.hom_inv_id P.π.hom)
  have h := (key _).symm.trans ((congrArg (fn (inv P.π.hom)) (π_two_one P)).trans (key _))
  exact absurd (congrArg (fun p : Pt intAlg × Pt intAlg => p.1.1) (Option.some.inj h)) (by decide)

/-- **Something else.** The smash product `ℤ ∧_S ℤ` with its identity as quotient map is not a
relative smash product of `ℤ` and `ℤ` over `ℤ`. -/
theorem not_exists_π_eq_id : ¬ ∃ P : RelativeSmash intRight intLeft,
    ∃ e : P.obj.obj ≅ smObj intAlg intAlg, P.π.hom ≫ e.hom = 𝟙 (smObj intAlg intAlg) := by
  rintro ⟨P, e, he⟩
  have h : P.π.hom = e.inv := (Iso.comp_hom_eq_id e).1 he
  exact not_isIso_π_int P ⟨e.hom, he, h ▸ e.hom_inv_id⟩

/-- **Something else.** A constant map, such as the map to a one-point S-module, is not the
quotient map of a relative smash product of `ℤ` and `ℤ` over `ℤ`. -/
theorem not_exists_π_const : ¬ ∃ P : RelativeSmash intRight intLeft,
    ∀ x y, fn P.π.hom x = fn P.π.hom y := fun ⟨P, h⟩ =>
  π_one_one_ne_π_one_two P (h _ _)

/-- **`ℤ/2 ∧_ℤ ℤ/3` is a point.** Neither module is the algebra: every relative smash product of
`ℤ/2` and `ℤ/3` over `ℤ` is a one-point S-module, though `ℤ/2 ∧_S ℤ/3` is not one. -/
theorem subsingleton_zmod_two_three
    (P : RelativeSmash (FoundationalLemmas.RelativeSmash.zmodRight 2)
      (FoundationalLemmas.RelativeSmash.zmodLeft 3)) :
    Subsingleton (car P.obj.obj) ∧
      ¬ Subsingleton (car (smObj (FoundationalLemmas.RelativeSmash.zmodAlg 2)
        (FoundationalLemmas.RelativeSmash.zmodAlg 3))) := by
  obtain ⟨Q, hQ⟩ := FoundationalLemmas.RelativeSmash.exists_relativeSmash_point
  obtain ⟨e, -, -⟩ := existsUnique_iso P Q
  refine ⟨⟨fun x y => ?_⟩, fun h => ?_⟩
  · have key : ∀ z, fn e.inv (fn e.hom z) = z := fun z =>
      congrArg (fun φ : P.obj.obj ⟶ P.obj.obj => fn φ z) e.hom_inv_id
    exact (key x).symm.trans ((congrArg (fn e.inv) (hQ.elim _ _)).trans (key y))
  · obtain ⟨x, hx⟩ := FoundationalLemmas.RelativeSmash.smash_zmod_nontrivial
    exact hx (h.elim _ _)

/-- `ℤ/2` and `ℤ/3` have a relative smash product over `ℤ`. -/
theorem nonempty_relativeSmash_zmod :
    Nonempty (RelativeSmash (FoundationalLemmas.RelativeSmash.zmodRight 2)
      (FoundationalLemmas.RelativeSmash.zmodLeft 3)) :=
  have ⟨P, _⟩ := FoundationalLemmas.RelativeSmash.exists_relativeSmash_point
  ⟨P⟩

/-- **A coequalizer that is not split.** The module of four points has a relative smash product
with itself over `ℤ`. -/
theorem nonempty_relativeSmash_four :
    Nonempty (RelativeSmash FoundationalLemmas.RelativeSmash.fourRight
      FoundationalLemmas.RelativeSmash.fourLeft) :=
  have := BasedSetModel.hasCoequalizers
  nonempty_relativeSmash _ _

end BasedSets

end CoordinateFree.RelativeSmashSanity
