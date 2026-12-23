import Canon.ClassicalLanglands.BunDeformation
import Canon.Lemmas.FurtherNotions.BorelBundle.Faithful
import Canon.Lemmas.FurtherNotions.BorelBundle.GLTwoFlag
import Canon.Lemmas.FurtherNotions.BorelBundle.Inclusions
import Canon.Lemmas.StatementNotions.InducedBundle.Inverse
import Canon.Lemmas.StatementNotions.InducedBundle.TrivialFamily
import Canon.Lemmas.StatementNotions.RankOne
import Canon.FurtherNotions.BorelBundle

/-!
# Tests for the maps between stacks of bundles

For every group:

* The maps take a family to the one that its torsors induce in the sense of
  `HopfAlgebra.BorelTorus.InducesGroupTorsor` and `HopfAlgebra.BorelTorus.InducesTorusTorsor`,
  naturally in the family.
* `Bun_T → Bun_G` and `Bun_B → Bun_T` take trivial families to trivial ones, and the morphism that a
  function with values in the group gives to the one that its composite with the homomorphism gives.
* `Bun_T → Bun_B → Bun_T` is isomorphic to the identity.
* The `T`-torsor induced from an object of `Bun_{N,F}` is the inverse image of `F`, and every family
  of `B`-torsors with such an identification comes from an object. One object is split: its
  `G`-torsor is the one that `F` induces. The map to `Bun_G` is invariant under the automorphisms of
  `F`.
* On automorphisms `Bun_T → Bun_G` and `Bun_B → Bun_G` lose nothing, also on the fibre `Bun_{N,F}`,
  while `Bun_B → Bun_T` loses exactly those given by functions with values in `N`.
* For `GL₂` a family of `B`-torsors is a vector bundle of rank two with a line subbundle. The maps
  take it to the vector bundle, and to the subbundle and the quotient; `Bun_T → Bun_G` takes two
  line bundles to their sum.
-/

noncomputable section

universe u

open AlgebraicGeometry.SchemeTorsor HopfPoint
open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsTheory.BunPicard Limits
open scoped MonObj TensorProduct

namespace FurtherNotions.BorelBundleSanity

open BorelBundle

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

section General

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}

/-- The map `Bun_B → Bun_G` takes a family to the one that it induces. -/
theorem exists_inducesGroupTorsor (b : Bun C P.borelGroup) :
    ∃ h : b.torsor.tot ⟶ ((borelToGroup P C).obj b).torsor.tot,
      BorelTorus.InducesGroupTorsor (𝟙 _) b.torsor ((borelToGroup P C).obj b).torsor h :=
  ⟨toInducedAlong P.borelInclusion b.torsor, by simp [borelToGroup, StatementNotions.inducedBundle],
    act_toInducedAlong _ _⟩

/-- The maps to the induced families are natural, so they determine the map `Bun_B → Bun_G` on
morphisms. -/
theorem exists_natural_borelToGroup :
    ∃ h : ∀ b : Bun C P.borelGroup, b.torsor.tot ⟶ ((borelToGroup P C).obj b).torsor.tot,
      (∀ b, BorelTorus.InducesGroupTorsor (𝟙 _) b.torsor ((borelToGroup P C).obj b).torsor (h b)) ∧
        ∀ {a b} (f : a ⟶ b), h a ≫ ((borelToGroup P C).map f).map.hom = f.map.hom ≫ h b :=
  ⟨fun b => toInducedAlong P.borelInclusion b.torsor,
    fun b => ⟨by simp [borelToGroup, StatementNotions.inducedBundle], act_toInducedAlong _ _⟩,
    fun f => toInducedAlong_inducedMapOver f.map⟩

/-- So does the map `Bun_{N,F} → Bun_G`. -/
theorem exists_inducesGroupTorsor_fixed {F : SchemeTorsor P.torusGroup C}
    (y : P.BunFixedTorus C F) :
    ∃ h : y.bundle.torsor.tot ⟶ ((fixedTorusToGroup P C F).obj y).torsor.tot,
      BorelTorus.InducesGroupTorsor (𝟙 _) y.bundle.torsor
        ((fixedTorusToGroup P C F).obj y).torsor h :=
  exists_inducesGroupTorsor y.bundle

/-- For the map `Bun_{N,F} → Bun_G` they are natural too. -/
theorem exists_natural_fixedTorusToGroup {F : SchemeTorsor P.torusGroup C} :
    ∃ h : ∀ y : P.BunFixedTorus C F,
        y.bundle.torsor.tot ⟶ ((fixedTorusToGroup P C F).obj y).torsor.tot,
      (∀ y, BorelTorus.InducesGroupTorsor (𝟙 _) y.bundle.torsor
          ((fixedTorusToGroup P C F).obj y).torsor (h y)) ∧
        ∀ {y z} (f : y ⟶ z), h y ≫ ((fixedTorusToGroup P C F).map f).map.hom =
          f.bundle.map.hom ≫ h z :=
  exists_natural_borelToGroup.elim fun h hh =>
    ⟨fun y => h y.bundle, fun y => hh.1 y.bundle, fun f => hh.2 f.bundle⟩

/-- The torsor of a family of `T`-torsors maps to that of its image under `Bun_T → Bun_G`,
equivariantly for the inclusion of the torus. -/
theorem exists_equivariant_torusToGroup (a : Bun C P.torusGroup) :
    ∃ h : a.torsor.tot ⟶ ((torusToGroup P C).obj a).torsor.tot,
      h ≫ ((torusToGroup P C).obj a).torsor.proj = a.torsor.proj ∧
      a.torsor.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ P.torusInclusion ≫ P.borelInclusion) ≫
        ((torusToGroup P C).obj a).torsor.act :=
  ⟨toInducedAlong (P.torusInclusion ≫ P.borelInclusion) a.torsor, toInducedAlong_proj _ _,
    act_toInducedAlong _ _⟩

/-- A map over the base from a torsor of the torus to one of the group that is equivariant for the
inclusion of the torus. -/
def IsTorusEquivariant {Y : Over (Spec (CommRingCat.of k))} (E : SchemeTorsor P.torusGroup Y)
    (F : SchemeTorsor P.ambientGroup Y) (h : E.tot ⟶ F.tot) : Prop :=
  h ≫ F.proj = E.proj ∧
    E.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ P.torusInclusion ≫ P.borelInclusion) ≫ F.act

/-- These maps are natural, so they determine the map `Bun_T → Bun_G` on morphisms. -/
theorem exists_natural_torusToGroup :
    ∃ h : ∀ a : Bun C P.torusGroup, a.torsor.tot ⟶ ((torusToGroup P C).obj a).torsor.tot,
      (∀ a, IsTorusEquivariant a.torsor ((torusToGroup P C).obj a).torsor (h a)) ∧
        ∀ {a b} (f : a ⟶ b), h a ≫ ((torusToGroup P C).map f).map.hom = f.map.hom ≫ h b :=
  ⟨fun a => toInducedAlong (P.torusInclusion ≫ P.borelInclusion) a.torsor,
    fun _ => ⟨toInducedAlong_proj _ _, act_toInducedAlong _ _⟩,
    fun f => toInducedAlong_inducedMapOver f.map⟩

/-- The map `Bun_T → Bun_G` takes trivial families to trivial ones, and the morphism of them that a
function with values in `T` gives to the one that the same function gives. -/
theorem exists_iso_torusToGroup_trivial :
    ∃ e : ∀ S : Over (Spec (CommRingCat.of k)),
        (torusToGroup P C).obj ⟨S, .trivial P.torusGroup (C ⊗ S)⟩ ≅
          ⟨S, .trivial P.ambientGroup (C ⊗ S)⟩,
      (∀ S, (e S).hom.base = 𝟙 S) ∧ ∀ {S' S} (f : S' ⟶ S) (σ : C ⊗ S' ⟶ P.torusGroup),
        (torusToGroup P C).map (Bun.translation f σ) ≫ (e S).hom =
          (e S').hom ≫ Bun.translation f (σ ≫ P.torusInclusion ≫ P.borelInclusion) :=
  StatementNotions.exists_iso_inducedAlong_trivial _

/-- The map `Bun_B → Bun_G` loses no morphism. -/
theorem faithful_borelToGroup : (borelToGroup P C).Faithful :=
  faithful_inducedBundle P.borelInclusion

/-- The map `Bun_T → Bun_G` loses no morphism. -/
theorem faithful_torusToGroup : (torusToGroup P C).Faithful :=
  faithful_inducedBundle (P.torusInclusion ≫ P.borelInclusion)

/-- The map `Bun_{N,F} → Bun_G` loses no morphism. -/
theorem faithful_fixedTorusToGroup (F : SchemeTorsor P.torusGroup C) :
    (fixedTorusToGroup P C F).Faithful where
  map_injective h := BorelTorus.BunFixedTorus.Hom.ext (faithful_borelToGroup.map_injective h)

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

/-- The map `Bun_B → Bun_T` takes a family to the one that it induces. -/
theorem exists_inducesTorusTorsor (b : Bun C P.borelGroup) :
    ∃ h : b.torsor.tot ⟶ ((borelToTorus P C hG).obj b).torsor.tot,
      BorelTorus.InducesTorusTorsor (𝟙 _) b.torsor ((borelToTorus P C hG).obj b).torsor h :=
  ⟨_, ((withInduced hG P).obj b).inducesTorus⟩

/-- The maps to the induced families are natural, so they determine the map `Bun_B → Bun_T` on
morphisms. -/
theorem exists_natural_borelToTorus :
    ∃ h : ∀ b : Bun C P.borelGroup, b.torsor.tot ⟶ ((borelToTorus P C hG).obj b).torsor.tot,
      (∀ b, BorelTorus.InducesTorusTorsor (𝟙 _) b.torsor ((borelToTorus P C hG).obj b).torsor
          (h b)) ∧
        ∀ {a b} (f : a ⟶ b), h a ≫ ((borelToTorus P C hG).map f).map.hom = f.map.hom ≫ h b :=
  ⟨fun b => toInducedAlong (torusProjection P hG) b.torsor,
    fun b => ((withInduced hG P).obj b).inducesTorus, fun f => toInducedAlong_inducedMapOver f.map⟩

/-- On trivial families the map `Bun_B → Bun_T` takes the morphism given by the product of a
function `τ` with values in `T` and one with values in `N` to the morphism given by `τ`. -/
theorem exists_iso_borelToTorus_mul :
    ∃ e : ∀ S : Over (Spec (CommRingCat.of k)),
        (borelToTorus P C hG).obj ⟨S, .trivial P.borelGroup (C ⊗ S)⟩ ≅
          ⟨S, .trivial P.torusGroup (C ⊗ S)⟩,
      (∀ S, (e S).hom.base = 𝟙 S) ∧ ∀ {S' S} (f : S' ⟶ S) (τ : C ⊗ S' ⟶ P.torusGroup)
        (n : C ⊗ S' ⟶ P.radicalGroup), (borelToTorus P C hG).map
            (Bun.translation f ((τ ≫ P.torusInclusion) * (n ≫ P.radicalInclusion))) ≫ (e S).hom =
          (e S').hom ≫ Bun.translation f τ := by
  obtain ⟨e, he, h⟩ :=
    StatementNotions.exists_iso_inducedAlong_trivial (C := C) (torusProjection P hG)
  refine ⟨e, he, fun f τ n => (h f _).trans ?_⟩
  rw [MonObj.mul_comp, Category.assoc, Category.assoc, torusInclusion_torusProjection,
    radicalInclusion_torusProjection, Category.comp_id, MonObj.comp_one, mul_one]
  rfl

/-- The `T`-torsor induced from the `B`-torsor that a `T`-torsor induces is the `T`-torsor. -/
theorem exists_iso_torus_borel_torus :
    ∃ e : 𝟭 (Bun C P.torusGroup) ≅
        StatementNotions.inducedBundle C P.torusInclusion ⋙ borelToTorus P C hG,
      ∀ a, Bun.Hom.base (e.hom.app a) = 𝟙 a.base :=
  StatementNotions.exists_iso_inducedBundle_comp (torusInclusion_torusProjection hG P)

/-- The `T`-torsor induced from an object of `Bun_{N,F}` is the inverse image of `F`. -/
theorem nonempty_mapOver_borelToTorus {F : SchemeTorsor P.torusGroup C}
    (y : P.BunFixedTorus C F) :
    Nonempty (SchemeTorsor.MapOver (fst C y.bundle.base)
      ((borelToTorus P C hG).obj y.bundle).torsor F) := by
  obtain ⟨h₁, h₂⟩ := (inducesTorusTorsor_iff hG).1 y.induces
  obtain ⟨θ, -, hθ, ha⟩ := exists_factor h₁ h₂
  exact ⟨⟨θ, isPullback_of_equivariant _ hθ ha, ha⟩⟩

/-- A family of `B`-torsors whose induced `T`-torsor is identified with the inverse image of `F`
comes from an object of `Bun_{N,F}`. -/
theorem exists_bunFixedTorus {F : SchemeTorsor P.torusGroup C} (b : Bun C P.borelGroup)
    (m : SchemeTorsor.MapOver (fst C b.base) ((borelToTorus P C hG).obj b).torsor F) :
    ∃ y : P.BunFixedTorus C F, y.bundle = b := by
  let m' : SchemeTorsor.MapOver (fst C b.base) (inducedAlong (torusProjection P hG) b.torsor) F := m
  refine ⟨⟨b, toInducedAlong (torusProjection P hG) b.torsor ≫ m'.hom,
    (inducesTorusTorsor_iff hG).2 ⟨?_, ?_⟩⟩, rfl⟩
  · rw [Category.assoc, m'.isPullback.w, toInducedAlong_proj_assoc]
  · rw [reassoc_of% act_toInducedAlong (torusProjection P hG) b.torsor, m'.act_hom, comp_lift_assoc]
    simp

/-- The map `Bun_B → Bun_T` takes trivial families to trivial ones, and the morphism of them that a
function `σ` with values in `B` gives to the one that `π ∘ σ` gives, for the homomorphism
`π : B → T` that is the identity on `T` and trivial on `N`. -/
theorem exists_iso_borelToTorus_trivial (π : P.borelGroup ⟶ P.torusGroup) [IsMonHom π]
    (hT : P.torusInclusion ≫ π = 𝟙 _) (hN : P.radicalInclusion ≫ π = 1) :
    ∃ e : ∀ S : Over (Spec (CommRingCat.of k)),
        (borelToTorus P C hG).obj ⟨S, .trivial P.borelGroup (C ⊗ S)⟩ ≅
          ⟨S, .trivial P.torusGroup (C ⊗ S)⟩,
      (∀ S, (e S).hom.base = 𝟙 S) ∧ ∀ {S' S} (f : S' ⟶ S) (σ : C ⊗ S' ⟶ P.borelGroup),
        (borelToTorus P C hG).map (Bun.translation f σ) ≫ (e S).hom =
          (e S').hom ≫ Bun.translation f (σ ≫ π) := by
  obtain rfl : π = torusProjection P hG := (existsUnique_torusProjection hG P).unique
    ⟨inferInstance, hT, hN⟩ (existsUnique_torusProjection hG P).choose_spec.1
  exact StatementNotions.exists_iso_inducedAlong_trivial _

include hG in
/-- **The split object.** The fibre `Bun_{N,F}` has an object whose `G`-torsor is the one that `F`
induces. -/
theorem exists_fixedTorusToGroup_iso (F : SchemeTorsor P.torusGroup C) :
    ∃ y : P.BunFixedTorus C F, Nonempty
      ((torusToGroup P C).obj (Bun.ofTorsor F) ≅ (fixedTorusToGroup P C F).obj y) := by
  let S := (Bun.ofTorsor F).base
  let E := F.pullback (fst C S)
  obtain ⟨-, h₁, h₂⟩ := toTorus_spec hG P E
  let t := toTorus hG P E ≫ F.pullbackFst (fst C S)
  have ht : t ≫ F.proj = (inducedAlong P.torusInclusion E).proj ≫ fst C S := by
    rw [Category.assoc, F.pullbackFst_proj, reassoc_of% h₁]
  have ha : (inducedAlong P.torusInclusion E).act ≫ t =
      lift (fst _ _ ≫ t) (snd _ _ ≫ torusProjection P hG) ≫ F.act := by
    rw [reassoc_of% h₂, F.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd,
      Category.assoc]
  let y : P.BunFixedTorus C F :=
    ⟨⟨S, inducedAlong P.torusInclusion E⟩, t, (inducesTorusTorsor_iff hG).2 ⟨ht, ha⟩⟩
  obtain ⟨θ, -⟩ := SatakeTheory.Tori.exists_inducedComposite P.torusInclusion P.borelInclusion E
    (whiskerLeft_id C S)
  let f : (torusToGroup P C).obj (Bun.ofTorsor F) ⟶ (fixedTorusToGroup P C F).obj y := ⟨𝟙 S, θ⟩
  exact ⟨y, ⟨@asIso _ _ _ _ f
    (StatementNotions.isIso_of_isIso_base f (inferInstanceAs (IsIso (𝟙 S))))⟩⟩

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A map of `T`-torsors changes the identification with a fixed torsor. -/
def changeTorus {F F' : SchemeTorsor P.torusGroup C} (t : F ⟶ F') :
    P.BunFixedTorus C F ⥤ P.BunFixedTorus C F' where
  obj y := ⟨y.bundle, y.toFixed ≫ t.hom,
    { comp_proj := by rw [Category.assoc, t.hom_proj, y.induces.comp_proj]
      torus_equivariant := by
        rw [reassoc_of% y.induces.torus_equivariant, t.act_hom, comp_lift_assoc]
        simp
      radical_invariant := by rw [reassoc_of% y.induces.radical_invariant] }⟩
  map f := ⟨f.bundle, by rw [reassoc_of% f.hom_toFixed]⟩

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The action of the torus.** The map `Bun_{N,F} → Bun_G` does not see the identification with
`F`: it is invariant under the automorphisms of `F`, among them the points of `T`. -/
theorem changeTorus_comp_fixedTorusToGroup {F F' : SchemeTorsor P.torusGroup C} (t : F ⟶ F') :
    changeTorus t ⋙ fixedTorusToGroup P C F' = fixedTorusToGroup P C F :=
  rfl

/-- The automorphisms of the trivial family that the map `Bun_B → Bun_T` makes trivial are those
given by functions with values in the unipotent radical. -/
theorem borelToTorus_map_translation_eq_id_iff {S : Over (Spec (CommRingCat.of k))}
    (σ : C ⊗ S ⟶ P.borelGroup) :
    (borelToTorus P C hG).map (Bun.translation (𝟙 S) σ) = 𝟙 _ ↔
      ∃ n : C ⊗ S ⟶ P.radicalGroup, n ≫ P.radicalInclusion = σ := by
  refine (map_translation_eq_id_iff (torusProjection P hG) σ).trans ⟨fun h => ?_, ?_⟩
  · obtain ⟨hinj, r, hr⟩ := exists_retraction hG P
    rw [torusProjection_eq hG hr] at h
    exact (BorelTorus.existsUnique_radical_point hinj hr σ h).exists
  · rintro ⟨n, rfl⟩
    rw [Category.assoc, radicalInclusion_torusProjection, MonObj.comp_one]

end General

section GLTwo

open AddMonoidAlgebra HopfAlgebra.GLTwoBorelTorus
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}

/-- **Sums of line bundles.** For `GL₂` the map `Bun_T → Bun_G` takes a family of torsors of the
diagonal torus to the sum of its two line bundles. -/
theorem nonempty_iso_torusToGroup_glTwo (a : Bun C (glTwo k).torusGroup) :
    Nonempty (((torusToGroup (glTwo k) C).obj a).torsor.associatedBundle (standardRep k) ≅
      (a.torsor.associatedBundle (FDComod.character k (e 0)) ⊞
        a.torsor.associatedBundle (FDComod.character k (e 1)) : (C ⊗ a.base).left.Modules)) :=
  nonempty_associatedBundle_torusToGroup a

/-- For powers `Lᵐ` and `Lⁿ` of a line bundle, as `𝒪(m)` and `𝒪(n)` on the projective line, the map
`Bun_T → Bun_G` reaches `Lᵐ ⊕ Lⁿ`. -/
theorem exists_torusToGroup_powers {S : Over (Spec (CommRingCat.of k))}
    (Q : SchemeTorsor (multiplicativeGroup k) (C ⊗ S)) (m n : ℤ) :
    ∃ E : SchemeTorsor (glTwo k).torusGroup (C ⊗ S),
      Nonempty (((torusToGroup (glTwo k) C).obj ⟨S, E⟩).torsor.associatedBundle (standardRep k) ≅
        (Q.associatedBundle (FDComod.character k m) ⊞
          Q.associatedBundle (FDComod.character k n) : (C ⊗ S).left.Modules)) := by
  obtain ⟨E, ⟨i⟩, ⟨j⟩⟩ := exists_torsor_powers Q m n
  let t : (E.associatedBundle (FDComod.character k (e 0)) ⊞
      E.associatedBundle (FDComod.character k (e 1)) : (C ⊗ S).left.Modules) ≅
    Q.associatedBundle (FDComod.character k m) ⊞ Q.associatedBundle (FDComod.character k n) :=
    Limits.biprod.mapIso i j
  exact ⟨E, (nonempty_associatedBundle_torusToGroup ⟨S, E⟩).map (· ≪≫ t)⟩

variable [CharZero k]

/-- **Transition functions.** For `GL₂` the map `Bun_B → Bun_T` takes the morphism of trivial
families that an upper triangular matrix `σ` of functions gives to the one that the diagonal entries
of `σ` give. -/
theorem exists_iso_borelToTorus_glTwo :
    ∃ r : AddMonoidAlgebra k (ℤ × ℤ) →ₐc[k] G k ⧸ (glTwo k).borel,
      (∀ i, r (single (e i) 1) = Ideal.Quotient.mk _ ((1 : k) ⊗ₜ GLTwo.x i i)) ∧
      ∃ t : ∀ S : Over (Spec (CommRingCat.of k)),
          (borelToTorus (glTwo k) C (LanglandsSatake.isReductive_glTwo k)).obj
              ⟨S, .trivial (glTwo k).borelGroup (C ⊗ S)⟩ ≅
            ⟨S, .trivial (glTwo k).torusGroup (C ⊗ S)⟩,
        (∀ S, (t S).hom.base = 𝟙 S) ∧
          ∀ {S' S} (f : S' ⟶ S) (σ : C ⊗ S' ⟶ (glTwo k).borelGroup),
            (borelToTorus (glTwo k) C (LanglandsSatake.isReductive_glTwo k)).map
                (Bun.translation f σ) ≫ (t S).hom =
              (t S').hom ≫ Bun.translation f (σ ≫ BorelTorus.borelProjection r) := by
  obtain ⟨r, hr, hr'⟩ := exists_torusProjection_glTwo k
  exact ⟨r, hr', exists_iso_borelToTorus_trivial _ _
    (by rw [← hr, torusInclusion_torusProjection]) (by rw [← hr, radicalInclusion_torusProjection])⟩

/-- **Extensions of line bundles.** A family of torsors of the upper triangular matrices gives a
vector bundle `E` of rank two with a line subbundle `L`. The map `Bun_B → Bun_G` takes it to `E` and
the map `Bun_B → Bun_T` to `L` and `E / L`. -/
theorem exists_extension_glTwo (b : Bun C (glTwo k).borelGroup) :
    ∃ S : ShortComplex (C ⊗ b.base).left.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ ((borelToTorus (glTwo k) C
        (LanglandsSatake.isReductive_glTwo k)).obj b).torsor.associatedBundle
          (FDComod.character k (e 0))) ∧
      Nonempty (S.X₂ ≅ ((borelToGroup (glTwo k) C).obj b).torsor.associatedBundle
        (standardRep k)) ∧
      Nonempty (S.X₃ ≅ ((borelToTorus (glTwo k) C
        (LanglandsSatake.isReductive_glTwo k)).obj b).torsor.associatedBundle
          (FDComod.character k (e 1))) :=
  exists_shortExact_glTwo b

/-- An object of `Bun_{N,F}` for `GL₂` gives an extension of the second line bundle of `F` by the
first, and the map to `Bun_G` takes it to the vector bundle in the middle. -/
theorem exists_extension_fixed_glTwo {F : SchemeTorsor (glTwo k).torusGroup C}
    (y : (glTwo k).BunFixedTorus C F) :
    ∃ S : ShortComplex (C ⊗ y.bundle.base).left.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ (Scheme.Modules.pullback (fst C y.bundle.base).left).obj
        (F.associatedBundle (FDComod.character k (e 0)))) ∧
      Nonempty (S.X₂ ≅ ((fixedTorusToGroup (glTwo k) C F).obj y).torsor.associatedBundle
        (standardRep k)) ∧
      Nonempty (S.X₃ ≅ (Scheme.Modules.pullback (fst C y.bundle.base).left).obj
        (F.associatedBundle (FDComod.character k (e 1)))) := by
  obtain ⟨S, hS, ⟨i⟩, h, ⟨j⟩⟩ := exists_shortExact_glTwo y.bundle
  exact ⟨S, hS, (nonempty_associatedBundle_fixed y _).map (i ≪≫ ·.symm), h,
    (nonempty_associatedBundle_fixed y _).map (j ≪≫ ·.symm)⟩

variable (k)

omit [CharZero k] in
/-- For `GL₂` a non-trivial automorphism of the trivial family for the upper triangular matrices
induces a non-trivial one. -/
theorem borelToGroup_glTwo_map_ne (C S : Over (Spec (CommRingCat.of k)))
    (σ : C ⊗ S ⟶ (glTwo k).borelGroup) (hσ : σ ≠ 1) :
    (borelToGroup (glTwo k) C).map (Bun.translation (𝟙 S) σ) ≠ 𝟙 _ := fun h =>
  hσ ((cancel_mono (glTwo k).borelInclusion).1
    (((map_translation_eq_id_iff (glTwo k).borelInclusion σ).1 h).trans (MonObj.one_comp _).symm))

end GLTwo

end FurtherNotions.BorelBundleSanity

end
