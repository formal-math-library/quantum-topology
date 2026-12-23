import Canon.ClassicalLanglands.Bun
import Canon.ClassicalLanglands.BunStack
import Canon.ClassicalLanglands.Torsor.Sanity
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Stack
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LineMaps
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.TorsorOfLine
import Canon.Lemmas.FurtherNotions.TorsorModification
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Tests for families of torsors

* The projection to test schemes makes the families a category fibred in groupoids, and for an
  affine group a stack. A family has automorphisms: those of the trivial one are the points of the
  group on `C × S`.
* Families of torsors of the multiplicative group are line bundles on `C × S`.
* On a smooth projective curve the trivial bundle of a split torus has modifications at a point by
  all cocharacters, no two of them isomorphic.
* The square roots of `2` are a family that is not locally trivial for the Zariski topology.
* On the empty scheme, and for the trivial group, there is one family for each test scheme.
* A scheme with an action that has no point, or the wrong fibres, is no family.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace ClassicalLanglands.BunSanity

section Curve

variable {k : Type u} [Field k] {C S : Over (Spec (CommRingCat.of k))}

/-- **Line bundles.** Every line bundle on `C × S` is that of a family of torsors of the
multiplicative group. -/
theorem exists_lineBundle {N : (C ⊗ S).left.Modules} (hN : N.IsInvertible) :
    ∃ P : SchemeTorsor (multiplicativeGroup k) (C ⊗ S),
      Nonempty ((⟨S, P⟩ : Bun C (multiplicativeGroup k)).torsor.characterLine ≅ N) :=
  SchemeTorsor.exists_characterLine_iso hN

/-- There is a morphism between two families of torsors of the multiplicative group over a map of
test schemes if and only if the line bundle of the first is the inverse image of that of the
second. -/
theorem exists_hom_iff_lineBundle (a b : Bun C (multiplicativeGroup k)) (g : a.base ⟶ b.base) :
    (∃ f : a ⟶ b, f.base = g) ↔ Nonempty
      ((Scheme.Modules.pullback (C ◁ g).left).obj b.torsor.characterLine ≅
        a.torsor.characterLine) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨@asIso _ _ _ _ _ (SchemeTorsor.isIso_adjoint_bundleComparison f.map)⟩
  · rintro ⟨e⟩
    let φ := (Scheme.Modules.pullbackPushforwardAdjunction (C ◁ g).left).homEquiv _ _ e.hom
    have : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction (C ◁ g).left).homEquiv
        b.torsor.characterLine a.torsor.characterLine).symm φ) := by
      rw [Equiv.symm_apply_apply]
      infer_instance
    obtain ⟨m, -⟩ := SchemeTorsor.existsUnique_mapOver_of_lineHom (f := C ◁ g) φ
    exact ⟨⟨g, m⟩, rfl⟩

/-- **Modifications at a point.** On a smooth projective curve a split torus with characters `M` has
for every cocharacter `D` a bundle `a D` that is trivial off the closed point `x`. It is trivial
only for `D = 0`, and no two of these bundles are isomorphic. -/
theorem exists_modifications [IsAlgClosed k] (M : Type u) [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [IsSmoothProjectiveCurve C.hom] {x : C.left}
    (hx : IsClosed ({x} : Set C.left)) {U : Over (Spec (CommRingCat.of k))} (j : U ⟶ C)
    [IsOpenImmersion j.left] (hj : Set.range j.left = {x}ᶜ) :
    ∃ a : (M →+ ℤ) → Bun C (SplitTorus.scheme k M), (∀ D, (a D).base = 𝟙_ _) ∧
      (∀ D, ∃ s : U ⊗ (a D).base ⟶ (a D).torsor.tot, s ≫ (a D).torsor.proj = j ▷ (a D).base) ∧
      (∀ D, (∃ s : C ⊗ (a D).base ⟶ (a D).torsor.tot, s ≫ (a D).torsor.proj = 𝟙 _) → D = 0) ∧
      ∀ D D', Nonempty (a D ≅ a D') → D = D' := by
  obtain ⟨P, h₁, h₂, h₃⟩ := FurtherNotions.TorsorModification.exists_torsors M hx
    (U := j.left.opensRange) fun y => by
      rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange, hj, Set.mem_compl_singleton_iff]
  let r : C ⊗ 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ C := fst C _
  let i : C ⟶ C ⊗ 𝟙_ (Over (Spec (CommRingCat.of k))) := lift (𝟙 C) (toUnit C)
  refine ⟨fun D => ⟨𝟙_ _, (P D).pullback r⟩, fun _ => rfl, fun D => ?_, fun D ⟨s, hs⟩ => h₂ D ?_,
    fun D D' ⟨e⟩ => h₃ D D' ?_⟩
  · obtain ⟨s, hs⟩ := h₁ D
    obtain ⟨q, hq, -⟩ := openOver_lift j.left.opensRange j subset_rfl
    exact ⟨((P D).isPullback_pullbackFst r).lift (fst U _ ≫ q ≫ s) (j ▷ _)
      (by rw [Category.assoc, Category.assoc, hs, hq]; exact (whiskerRight_fst j _).symm),
      IsPullback.lift_snd _ _ _ _⟩
  · refine ⟨i ≫ s ≫ (P D).pullbackFst r, ?_⟩
    rw [Category.assoc, Category.assoc, ((P D).isPullback_pullbackFst r).w, reassoc_of% hs]
    exact lift_fst _ _
  · have hb : Bun.Hom.base e.hom = 𝟙 _ := toUnit_unique _ _
    let m := (SchemeTorsor.MapOver.ofPullback (P D) r).lift
      (SchemeTorsor.MapOver.idMap (P D) rfl) i (lift_fst _ _)
    exact ⟨((m.comp e.hom.map).comp (SchemeTorsor.MapOver.ofPullback (P D') r)).toIso (by
      rw [hb, whiskerLeft_id, Category.comp_id]
      exact lift_fst _ _)⟩

end Curve

/-- **Families need not be locally trivial for the Zariski topology:** on a scheme over `ℚ` the
square roots of `2` have no section over a neighbourhood of a rational point. -/
theorem exists_not_zariski_trivial (C : Over (Spec (CommRingCat.of ℚ))) :
    ∃ a : Bun C (SchemeTorsor.Kernel SchemeTorsor.squaring), a.base = 𝟙_ _ ∧
      ∀ {U : Over (Spec (CommRingCat.of ℚ))} (j : U ⟶ C ⊗ a.base),
        (∃ s : U ⟶ a.torsor.tot, s ≫ a.torsor.proj = j) → IsEmpty (𝟙_ _ ⟶ U) :=
  ⟨⟨𝟙_ _, SchemeTorsor.rootsOfTwo.pullback (toUnit _)⟩, rfl, fun _ ⟨s, _⟩ => ⟨fun p =>
    SchemeTorsor.isEmpty_rootsOfTwo.false
      (p ≫ s ≫ SchemeTorsor.rootsOfTwo.pullbackFst (toUnit _))⟩⟩

variable {B : Scheme.{u}} {C G : Over B} [GrpObj G]

/-- **The families form a category fibred in groupoids** over the test schemes. -/
theorem isFiberedInGroupoids : (Bun.toBase : Bun C G ⥤ Over B).IsFiberedInGroupoids :=
  inferInstance

/-- **The families under an affine group form a stack** for the étale topology. -/
theorem isStackInGroupoids [IsAffineHom G.hom] :
    (Bun.toBase : Bun C G ⥤ Over B).IsStackInGroupoids (Scheme.etaleTopology.over B) :=
  Bun.isStackInGroupoids

/-- **Unique factorisation.** A morphism of families factors uniquely over each factor of its map of
test schemes. -/
theorem existsUnique_factor {a b c : Bun C G} (f : b ⟶ c) (h : a ⟶ c) (g : a.base ⟶ b.base)
    (w : g ≫ f.base = h.base) : ∃! m : a ⟶ b, m.base = g ∧ m ≫ f = h := by
  have w' : (C ◁ g) ≫ (C ◁ f.base) = C ◁ h.base := by rw [← w, MonoidalCategory.whiskerLeft_comp]
  refine ⟨⟨g, f.map.lift h.map _ w'⟩, ⟨rfl, Bun.Hom.ext' w (f.map.lift_hom_fst h.map _ w')⟩, ?_⟩
  rintro m ⟨rfl, rfl⟩
  exact Bun.Hom.ext' rfl (f.map.isPullback.hom_ext (f.map.lift_hom_fst (m ≫ f).map _ w').symm
    (m.map.isPullback.w.trans (f.map.lift (m ≫ f).map _ w').isPullback.w.symm))

/-- A family of torsors lies over the fixed scheme `C`. -/
theorem nonempty_tot_hom (a : Bun C G) : Nonempty (a.torsor.tot ⟶ C) :=
  ⟨a.torsor.proj ≫ fst C a.base⟩

/-- The inverse image of a family along a map of test schemes, with its map to the family. -/
theorem exists_hom_of_base (a : Bun C G) {S : Over B} (g : S ⟶ a.base) :
    ∃ (T : SchemeTorsor G (C ⊗ S)) (f : (⟨S, T⟩ : Bun C G) ⟶ a), f.base = g :=
  ⟨a.torsor.pullback (C ◁ g), ⟨g, SchemeTorsor.MapOver.ofPullback a.torsor _⟩, rfl⟩

/-- A morphism over an isomorphism of test schemes is invertible on total spaces. -/
theorem isIso_hom_of_isIso_base {a b : Bun C G} (f : a ⟶ b) (h : IsIso f.base) : IsIso f.map.hom :=
  IsPullback.isIso_fst_of_isIso f.map.isPullback inferInstance

/-- On affine test schemes the morphisms of families are those of the stack of bundles on
algebras. -/
theorem bunPoint_hom_bijective {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G]
    (A C : BunPoint X G) : Function.Bijective fun m : BunPoint.Hom A C =>
      (⟨(algSpec k).map m.map.op, m.torsor⟩ :
        Bun.Hom (⟨_, C.torsor⟩ : Bun X G) ⟨_, A.torsor⟩) := by
  refine ⟨fun m n h => BunPoint.Hom.ext ?_ (congrArg (fun f => f.map.hom) h), fun f => ?_⟩
  · exact Quiver.Hom.op_inj ((algSpec k).map_injective (congrArg Bun.Hom.base h))
  · obtain ⟨b, t⟩ := f
    obtain ⟨g, rfl⟩ := (algSpec k).map_surjective b
    exact ⟨⟨g.unop, t⟩, rfl⟩

/-- Two points of a family over one point of `C × S` differ by exactly one point of the group. -/
theorem existsUnique_translation (a : Bun C G) {T : Over B} (p q : T ⟶ a.torsor.tot)
    (h : p ≫ a.torsor.proj = q ≫ a.torsor.proj) :
    ∃! g : T ⟶ G, lift p g ≫ a.torsor.action.act = q :=
  SchemeTorsorTests.existsUnique_translation a.torsor p q h

/-- A family has a point over every point of `C × S`: a scheme with an action and a map to
`C × S` that misses one is no family. -/
theorem nonempty_tot (a : Bun C G) [Nonempty ↥(C ⊗ a.base).left] :
    Nonempty ↥a.torsor.tot.left :=
  SchemeTorsorTests.nonempty_tot a.torsor

/-- A family under the trivial group is its base `C × S`: torsors under it have no twist. -/
theorem isIso_proj_trivialGroup (a : Bun C (𝟙_ (Over B))) : IsIso a.torsor.proj.left := by
  have := a.torsor.flat
  have := a.torsor.surjective
  have := a.torsor.locallyOfFinitePresentation
  have hact : a.torsor.action.act = fst a.torsor.tot (𝟙_ (Over B)) := by
    have e := a.torsor.action.act_one_point (fst a.torsor.tot (𝟙_ (Over B)))
    rwa [toUnit_unique (1 : _ ⟶ 𝟙_ (Over B)) (snd _ _), lift_fst_snd, Category.id_comp] at e
  have : IsIso (fst a.torsor.tot (𝟙_ (Over B))) := inferInstanceAs (IsIso (ρ_ _).hom)
  have : IsIso (pullback.fst a.torsor.proj.left a.torsor.proj.left) := by
    have hpb := a.torsor.isPullback.map (Over.forget B)
    have : IsIso ((Over.forget B).map a.torsor.action.act) := by rw [hact]; infer_instance
    change IsIso (pullback.fst ((Over.forget B).map a.torsor.proj)
      ((Over.forget B).map a.torsor.proj))
    rw [← hpb.isoPullback_inv_fst]
    infer_instance
  exact MorphismProperty.of_pullback_fst_of_descendsAlong
    (P := MorphismProperty.isomorphisms Scheme.{u})
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (f := a.torsor.proj.left) (g := a.torsor.proj.left) ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ ‹_›

/-- The point with the trivial action of `𝔾_m` is no family over the point, though it is a scheme
with an action over it: the projection of a family of `𝔾_m`-torsors there is not invertible. -/
theorem not_isIso_proj_gm
    (a : Bun (𝟙_ (Over (Spec (CommRingCat.of ℚ)))) SchemeTorsorTests.gm)
    (h : a.base = 𝟙_ (Over (Spec (CommRingCat.of ℚ)))) : ¬ IsIso a.torsor.proj := by
  obtain ⟨S, P⟩ := a
  subst h
  intro hP
  exact SchemeTorsorTests.gm_torsor_point.2 (P.pullback (λ_ _).inv)
    (inferInstanceAs (IsIso (Limits.pullback.snd P.proj (λ_ _).inv)))

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- The trivial family. -/
def trivialFamily (S : Over B) : Bun C G :=
  ⟨S, SchemeTorsor.trivial G (C ⊗ S)⟩

/-- A map of test schemes gives a map of trivial families. -/
def trivialFamilyMap {S' S : Over B} (g : S' ⟶ S) :
    (trivialFamily S' : Bun C G) ⟶ trivialFamily S where
  base := g
  map :=
    { hom := lift (fst (C ⊗ S') G ≫ (C ◁ g)) (snd (C ⊗ S') G)
      isPullback := isPullback_map_fst (C ◁ g) G
      act_hom := by
        change lift (fst ((C ⊗ S') ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
            lift (fst (C ⊗ S') G ≫ (C ◁ g)) (snd (C ⊗ S') G) =
          lift (fst ((C ⊗ S') ⊗ G) G ≫ lift (fst (C ⊗ S') G ≫ (C ◁ g)) (snd (C ⊗ S') G))
              (snd _ _) ≫
            lift (fst ((C ⊗ S) ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
        apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul] }

/-- The maps of trivial families compose as the maps of test schemes do. -/
theorem trivialFamilyMap_comp {S'' S' S : Over B} (g : S'' ⟶ S') (h : S' ⟶ S) :
    (trivialFamilyMap (g ≫ h) : (trivialFamily S'' : Bun C G) ⟶ _) =
      trivialFamilyMap g ≫ trivialFamilyMap h :=
  Bun.Hom.ext' rfl (by
    change lift (fst (C ⊗ S'') G ≫ (C ◁ (g ≫ h))) (snd (C ⊗ S'') G) =
      lift (fst (C ⊗ S'') G ≫ (C ◁ g)) (snd (C ⊗ S'') G) ≫
        lift (fst (C ⊗ S') G ≫ (C ◁ h)) (snd (C ⊗ S') G)
    apply CartesianMonoidalCategory.hom_ext <;> simp)

/-- The projection sends the map of trivial families over `g` to `g`. -/
theorem toBase_map_trivialFamilyMap {S' S : Over B} (g : S' ⟶ S) :
    (Bun.toBase (C := C) (G := G)).map (trivialFamilyMap g) = g :=
  rfl

/-- Every test scheme is the test scheme of a family. -/
theorem exists_toBase_obj_eq (S : Over B) : ∃ a : Bun C G, Bun.toBase.obj a = S :=
  ⟨trivialFamily S, rfl⟩

/-- If every torsor is its base, the families are the test schemes. -/
theorem isEquivalence_of_isIso_proj (h : ∀ a : Bun C G, IsIso a.torsor.proj) :
    (Bun.toBase : Bun C G ⥤ Over B).IsEquivalence where
  faithful := ⟨fun {a b f g} e => Bun.Hom.ext' e (by
    have := h b
    rw [← cancel_mono b.torsor.proj, f.map.isPullback.w, g.map.isPullback.w]
    exact congrArg (fun t => a.torsor.proj ≫ C ◁ t) e)⟩
  full := ⟨fun {a b} (g : a.base ⟶ b.base) => by
    have := h a
    have := h b
    exact ⟨⟨g, a.torsor.proj ≫ C ◁ g ≫ inv b.torsor.proj, IsPullback.of_vert_isIso ⟨by simp⟩, by
      rw [← cancel_mono b.torsor.proj]
      simp [reassoc_of% a.torsor.act_proj, b.torsor.act_proj]⟩, rfl⟩⟩
  essSurj := ⟨fun S => ⟨trivialFamily S, ⟨Iso.refl S⟩⟩⟩

/-- **The empty scheme** has one family for each test scheme. -/
theorem isEquivalence_of_isEmpty [IsEmpty C.left] :
    (Bun.toBase : Bun C G ⥤ Over B).IsEquivalence :=
  isEquivalence_of_isIso_proj fun a => by
    have : IsEmpty (C ⊗ a.base).left := Function.isEmpty (fst C a.base).left
    have : IsIso ((Over.forget B).map a.torsor.proj) := isIso_of_isEmpty a.torsor.proj.left
    exact isIso_of_reflects_iso _ (Over.forget B)

/-- **The trivial group** has one family for each test scheme. -/
theorem isEquivalence_trivialGroup : (Bun.toBase : Bun C (𝟙_ (Over B)) ⥤ Over B).IsEquivalence := by
  have : Flat (𝟙_ (Over B)).hom := inferInstanceAs (Flat (𝟙 B))
  have : LocallyOfFinitePresentation (𝟙_ (Over B)).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (𝟙 B))
  refine isEquivalence_of_isIso_proj fun a => ?_
  have : IsIso ((Over.forget B).map a.torsor.proj) := isIso_proj_trivialGroup a
  exact isIso_of_reflects_iso _ (Over.forget B)

/-- Left multiplication by a point `g : C × S → G` is an automorphism of the trivial family over
the identity of its test scheme. -/
def gaugeMap {S : Over B} (g : C ⊗ S ⟶ G) :
    (trivialFamily S : Bun C G) ⟶ trivialFamily S where
  base := 𝟙 S
  map :=
    { hom := lift (fst (C ⊗ S) G) ((fst (C ⊗ S) G ≫ g) * snd (C ⊗ S) G)
      isPullback := by
        have : IsIso (lift (fst (C ⊗ S) G) ((fst (C ⊗ S) G ≫ g) * snd (C ⊗ S) G)) :=
          ⟨lift (fst (C ⊗ S) G) ((fst (C ⊗ S) G ≫ g⁻¹) * snd (C ⊗ S) G),
            by apply CartesianMonoidalCategory.hom_ext <;>
              simp [MonObj.comp_mul, GrpObj.comp_inv],
            by apply CartesianMonoidalCategory.hom_ext <;>
              simp [MonObj.comp_mul, GrpObj.comp_inv]⟩
        change IsPullback (lift (fst (C ⊗ S) G) ((fst (C ⊗ S) G ≫ g) * snd (C ⊗ S) G))
          (fst (C ⊗ S) G) (fst (C ⊗ S) G) (C ◁ 𝟙 S)
        exact IsPullback.of_horiz_isIso ⟨by simp⟩
      act_hom := by
        change lift (fst ((C ⊗ S) ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
            lift (fst (C ⊗ S) G) ((fst (C ⊗ S) G ≫ g) * snd (C ⊗ S) G) =
          lift (fst ((C ⊗ S) ⊗ G) G ≫ lift (fst (C ⊗ S) G)
              ((fst (C ⊗ S) G ≫ g) * snd (C ⊗ S) G)) (snd _ _) ≫
            lift (fst ((C ⊗ S) ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
        apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc] }

/-- The automorphisms of the trivial family over the identity of `S` are the points of the group
on `C × S`, one for each point. -/
theorem gaugeMap_bijective (S : Over B) :
    Function.Bijective fun g : C ⊗ S ⟶ G =>
      (⟨gaugeMap g, rfl⟩ :
        {f : (trivialFamily S : Bun C G) ⟶ trivialFamily S // f.base = 𝟙 S}) := by
  let e : C ⊗ S ⟶ (C ⊗ S) ⊗ G := lift (𝟙 _) 1
  refine ⟨fun g h hgh => ?_, fun ⟨f, hf⟩ => ?_⟩
  · have hh : lift (fst (C ⊗ S) G) ((fst (C ⊗ S) G ≫ g) * snd (C ⊗ S) G) =
        lift (fst (C ⊗ S) G) ((fst (C ⊗ S) G ≫ h) * snd (C ⊗ S) G) :=
      congrArg (fun f => f.1.map.hom) hgh
    simpa [e, MonObj.comp_mul] using (e ≫= hh) =≫ snd (C ⊗ S) G
  · let F : (C ⊗ S) ⊗ G ⟶ (C ⊗ S) ⊗ G := f.map.hom
    have hw : F ≫ fst (C ⊗ S) G = fst (C ⊗ S) G :=
      f.map.isPullback.w.trans ((congrArg (fun t : S ⟶ S => fst (C ⊗ S) G ≫ C ◁ t) hf).trans
        (by simp))
    have ha : lift (fst ((C ⊗ S) ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫ F =
        lift (fst ((C ⊗ S) ⊗ G) G ≫ F) (snd _ _) ≫
          lift (fst ((C ⊗ S) ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) :=
      f.map.act_hom
    refine ⟨e ≫ F ≫ snd _ _, Subtype.ext (Bun.Hom.ext' hf.symm ?_)⟩
    change lift (fst (C ⊗ S) G) ((fst (C ⊗ S) G ≫ e ≫ F ≫ snd _ _) * snd (C ⊗ S) G) = F
    apply CartesianMonoidalCategory.hom_ext
    · simp [hw]
    · have h₁ : lift (fst (C ⊗ S) G ≫ e) (snd (C ⊗ S) G) ≫
          lift (fst ((C ⊗ S) ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) = 𝟙 _ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [e, MonObj.comp_mul]
      have h₂ := (lift (fst (C ⊗ S) G ≫ e) (snd (C ⊗ S) G) ≫= ha) =≫ snd (C ⊗ S) G
      rw [← Category.assoc, ← Category.assoc, h₁, Category.id_comp] at h₂
      refine Eq.trans ?_ h₂.symm
      simp [MonObj.comp_mul]

/-- **Families have automorphisms:** if the group has a point besides `1` on some `C × S`, a
morphism is not determined by its map of test schemes. -/
theorem not_faithful_toBase {S : Over B} {g : C ⊗ S ⟶ G} (hg : g ≠ 1) :
    ¬ (Bun.toBase : Bun C G ⥤ Over B).Faithful := by
  intro h
  have e : gaugeMap g = gaugeMap 1 := h.map_injective rfl
  exact hg ((gaugeMap_bijective S).1 (Subtype.ext e))

/-- A family has a section over `C × S` if and only if it is trivial. -/
theorem exists_section_iff (a : Bun C G) :
    (∃ s : C ⊗ a.base ⟶ a.torsor.tot, s ≫ a.torsor.proj = 𝟙 _) ↔
      Nonempty (trivialFamily a.base ≅ a) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨e⟩ := SchemeTorsorTests.nonempty_iso_trivial a.torsor s hs
    have w : 𝟙 (C ⊗ a.base) = C ◁ 𝟙 a.base := (MonoidalCategory.whiskerLeft_id C a.base).symm
    let f : (trivialFamily a.base : Bun C G) ⟶ a := ⟨𝟙 a.base,
      (SchemeTorsor.MapOver.ofIso e).compOver (SchemeTorsor.MapOver.idMap a.torsor rfl)
        ((Category.comp_id _).trans w)⟩
    have : IsIso (Bun.toBase.map f) := inferInstanceAs (IsIso (𝟙 a.base))
    exact ⟨@asIso _ _ _ _ f
      (Functor.IsStronglyCartesian.isIso_of_base_isIso Bun.toBase (Bun.toBase.map f) f)⟩
  · have key {b : Bun C G} (e : b ≅ a) (u : C ⊗ b.base ⟶ b.torsor.tot)
        (hu : u ≫ b.torsor.proj = 𝟙 _) :
        (C ◁ Bun.Hom.base e.inv ≫ u ≫ e.hom.map.hom) ≫ a.torsor.proj = 𝟙 _ := by
      rw [Category.assoc, Category.assoc, e.hom.map.isPullback.w, reassoc_of% hu,
        ← MonoidalCategory.whiskerLeft_comp, ← Bun.comp_base, e.inv_hom_id, Bun.id_base,
        MonoidalCategory.whiskerLeft_id]
    exact fun ⟨e⟩ => ⟨_, key e (lift (𝟙 _) 1) (lift_fst _ _)⟩

/-- The automorphisms compose as the points multiply. -/
theorem gaugeMap_mul {S : Over B} (g h : C ⊗ S ⟶ G) :
    gaugeMap (g * h) = gaugeMap h ≫ gaugeMap g :=
  Bun.Hom.ext' (Category.comp_id (𝟙 S)).symm (by
    change lift (fst (C ⊗ S) G) ((fst (C ⊗ S) G ≫ (g * h)) * snd (C ⊗ S) G) =
      lift (fst (C ⊗ S) G) ((fst (C ⊗ S) G ≫ h) * snd (C ⊗ S) G) ≫
        lift (fst (C ⊗ S) G) ((fst (C ⊗ S) G ≫ g) * snd (C ⊗ S) G)
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc])

end ClassicalLanglands.BunSanity

end
