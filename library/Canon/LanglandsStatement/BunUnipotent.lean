import Canon.ClassicalLanglands.BunBorel
import Canon.ClassicalLanglands.BunStack

/-!
# Bundles for a Borel subgroup with fixed torus bundle, as a stack on algebras

For a Borel subgroup `B` with maximal torus `T` of an affine group `G` over an algebraically closed
field `k`, a scheme `C` and a `T`-torsor `F` on `C`, a point over an algebra `R` of
`Bun_{N,F}` is a `B`-torsor on `C_R` whose induced `T`-torsor is the inverse image of `F`, carried
together with the `G`-torsor induced from it.  Taking the latter is the map to `Bun_G`.

## Main definitions

* `LanglandsStatement.BunUnipotentPoint`: the category of points.
* `LanglandsStatement.bunUnipotentStack`: `Bun_{N,F}` as a prestack in groupoids on algebras.
* `LanglandsStatement.bunUnipotentToBunGroup`: its map to the stack of `G`-bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  (C : Over (Spec (CommRingCat.of k))) (F : SchemeTorsor P.torusGroup C)

/-- An `R`-point of `Bun_{N,F}`: a `B`-torsor on `C_R`, an identification of its induced
`T`-torsor with the inverse image of `F`, and its induced `G`-torsor.

See more: glc-i-construction-functor p.12
Convention: induced torsors are given by the maps out of the Borel torsor that determine them; F may be any torus torsor, the source's case being the push-out of a square root of the canonical bundle along 2ρ. -/
structure BunUnipotentPoint : Type (u + 1) where
  /-- The `B`-bundle. -/
  borel : BunPoint C P.borelGroup
  /-- The map to `F`. -/
  toFixed : borel.torsor.tot ⟶ F.tot
  fixed : InducesTorusTorsor (fst C _) borel.torsor F toFixed
  /-- The induced `G`-torsor. -/
  group : SchemeTorsor P.ambientGroup (C ⊗ (algSpec (CommRingCat.of k)).obj (op borel.algebra))
  /-- The map that exhibits it. -/
  toGroup : borel.torsor.tot ⟶ group.tot
  inducesGroup : InducesGroupTorsor (𝟙 _) borel.torsor group toGroup

namespace BunUnipotentPoint

variable {P C F}

/-- The `G`-bundle of a point. -/
abbrev groupPoint (A : BunUnipotentPoint P C F) : BunPoint C P.ambientGroup :=
  ⟨A.borel.algebra, A.group⟩

/-- A morphism of points over a map of algebras: compatible morphisms of the bundles. -/
structure Hom (A A' : BunUnipotentPoint P C F) where
  /-- The morphism of `B`-bundles. -/
  borel : A.borel ⟶ A'.borel
  /-- The morphism of `G`-bundles. -/
  group : A.groupPoint ⟶ A'.groupPoint
  group_map : group.map = borel.map
  hom_toFixed : borel.torsor.hom ≫ A.toFixed = A'.toFixed
  hom_toGroup : borel.torsor.hom ≫ A.toGroup = A'.toGroup ≫ group.torsor.hom

@[ext]
theorem Hom.ext {A A' : BunUnipotentPoint P C F} {m n : Hom A A'} (hb : m.borel = n.borel)
    (hg : m.group = n.group) : m = n := by
  obtain ⟨b, g, _, _, _⟩ := m
  obtain ⟨b', g', _, _, _⟩ := n
  obtain rfl : b = b' := hb
  obtain rfl : g = g' := hg
  rfl

instance category : Category.{u} (BunUnipotentPoint P C F) where
  Hom := Hom
  id A :=
    { borel := 𝟙 _
      group := 𝟙 _
      group_map := rfl
      hom_toFixed := Category.id_comp _
      hom_toGroup := (Category.id_comp _).trans (Category.comp_id _).symm }
  comp m n :=
    { borel := m.borel ≫ n.borel
      group := m.group ≫ n.group
      group_map := congrArg₂ (· ≫ ·) m.group_map n.group_map
      hom_toFixed := (Category.assoc _ _ _).trans
        ((congrArg (n.borel.torsor.hom ≫ ·) m.hom_toFixed).trans n.hom_toFixed)
      hom_toGroup := by
        change (n.borel.torsor.hom ≫ m.borel.torsor.hom) ≫ _ =
          _ ≫ n.group.torsor.hom ≫ m.group.torsor.hom
        rw [Category.assoc, m.hom_toGroup, reassoc_of% n.hom_toGroup] }
  id_comp m := Hom.ext (Category.id_comp m.borel) (Category.id_comp m.group)
  comp_id m := Hom.ext (Category.comp_id m.borel) (Category.comp_id m.group)
  assoc m n o := Hom.ext (Category.assoc m.borel n.borel o.borel)
    (Category.assoc m.group n.group o.group)

variable (P C F) in
/-- The algebra under a point. -/
def toAlgebra : BunUnipotentPoint P C F ⥤ CommAlgCat.{u} k where
  obj A := A.borel.algebra
  map m := m.borel.map
  map_id _ := rfl
  map_comp _ _ := rfl

theorem exists_lift (A : BunUnipotentPoint P C F) {R : CommAlgCat.{u} k}
    (f : A.borel.algebra ⟶ R) :
    ∃ (A' : BunUnipotentPoint P C F) (m : A ⟶ A'), (toAlgebra P C F).IsHomLift f m := by
  let g := C ◁ (algSpec (CommRingCat.of k)).map f.op
  let E := A.borel.torsor.pullback g
  let mB := SchemeTorsor.MapOver.ofPullback A.borel.torsor g
  let mG := SchemeTorsor.MapOver.ofPullback A.group g
  have hA := A.inducesGroup.comp_proj
  rw [Category.comp_id] at hA
  let t : E.tot ⟶ (A.group.pullback g).tot :=
    mG.isPullback.lift (mB.hom ≫ A.toGroup) E.proj
      (by rw [Category.assoc, hA, mB.isPullback.w])
  have ht₁ : t ≫ mG.hom = mB.hom ≫ A.toGroup := mG.isPullback.lift_fst _ _ _
  have ht₂ : t ≫ (A.group.pullback g).proj = E.proj := mG.isPullback.lift_snd _ _ _
  have hT : InducesTorusTorsor (fst C _) E F (mB.hom ≫ A.toFixed) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Category.assoc, A.fixed.comp_proj, reassoc_of% mB.isPullback.w, whiskerLeft_fst]
    · have h := lift (fst E.tot P.torusGroup ≫ mB.hom) (snd E.tot P.torusGroup) ≫=
        A.fixed.torus_equivariant
      rw [reassoc_of% mB.act_hom]
      simp only [E, comp_lift_assoc, lift_fst_assoc, lift_fst, lift_snd, lift_snd_assoc,
        Category.assoc] at h ⊢
      exact h
    · have h := lift (fst E.tot P.radicalGroup ≫ mB.hom) (snd E.tot P.radicalGroup) ≫=
        A.fixed.radical_invariant
      rw [reassoc_of% mB.act_hom]
      simp only [E, comp_lift_assoc, lift_fst_assoc, lift_fst, lift_snd, lift_snd_assoc,
        Category.assoc] at h ⊢
      exact h
  have hG : InducesGroupTorsor (𝟙 _) E (A.group.pullback g) t := by
    refine ⟨by rw [Category.comp_id, ht₂], mG.isPullback.hom_ext ?_ ?_⟩
    · have h := lift (fst E.tot P.borelGroup ≫ mB.hom) (snd E.tot P.borelGroup) ≫=
        A.inducesGroup.equivariant
      simp only [Category.assoc, ht₁]
      rw [reassoc_of% mB.act_hom, mG.act_hom]
      simp only [comp_lift_assoc, lift_fst_assoc, lift_snd, lift_snd_assoc,
        Category.assoc, ht₁] at h ⊢
      exact h
    · simp only [Category.assoc, ht₂, SchemeTorsor.act_proj, lift_fst_assoc]
  let A' : BunUnipotentPoint P C F :=
    ⟨⟨R, E⟩, mB.hom ≫ A.toFixed, hT, A.group.pullback g, t, hG⟩
  let m : A ⟶ A' :=
    { borel := ⟨f, mB⟩
      group := ⟨f, mG⟩
      group_map := rfl
      hom_toFixed := by simp [A', mB]
      hom_toGroup := ht₁.symm }
  exact ⟨A', m, IsHomLift.map (toAlgebra P C F) m⟩

theorem isStronglyCocartesian {A A' : BunUnipotentPoint P C F} (m : A ⟶ A') :
    (toAlgebra P C F).IsStronglyCocartesian ((toAlgebra P C F).map m) m :=
  DerivedGeometry.ClassicalPrestack.isStronglyCocartesian_of_unique _ m
    fun {D} (g : A'.borel.algebra ⟶ D.borel.algebra) n h => by
    replace h : n.borel.map = m.borel.map ≫ g := h
    have hw : (C ◁ (algSpec (CommRingCat.of k)).map g.op) ≫
        C ◁ (algSpec (CommRingCat.of k)).map m.borel.map.op =
          C ◁ (algSpec (CommRingCat.of k)).map n.borel.map.op := by simp [h]
    have hw' : (C ◁ (algSpec (CommRingCat.of k)).map g.op) ≫
        C ◁ (algSpec (CommRingCat.of k)).map m.group.map.op =
          C ◁ (algSpec (CommRingCat.of k)).map n.group.map.op := by
      rw [m.group_map, n.group_map]
      exact hw
    let lB := m.borel.torsor.lift n.borel.torsor _ hw
    let lG := m.group.torsor.lift n.group.torsor _ hw'
    have hB : lB.hom ≫ m.borel.torsor.hom = n.borel.torsor.hom :=
      SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
    have hG : lG.hom ≫ m.group.torsor.hom = n.group.torsor.hom :=
      SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
    have hcomp : lB.hom ≫ A'.toGroup = D.toGroup ≫ lG.hom := by
      have hA' := A'.inducesGroup.comp_proj
      have hD := D.inducesGroup.comp_proj
      rw [Category.comp_id] at hA' hD
      refine m.group.torsor.isPullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, ← m.hom_toGroup, reassoc_of% hB, hG, n.hom_toGroup]
      · rw [Category.assoc, Category.assoc, hA', lB.isPullback.w, lG.isPullback.w,
          reassoc_of% hD]
    let χ : A' ⟶ D :=
      { borel := ⟨g, lB⟩
        group := ⟨g, lG⟩
        group_map := rfl
        hom_toFixed := by
          change lB.hom ≫ _ = _
          rw [← m.hom_toFixed, reassoc_of% hB, n.hom_toFixed]
        hom_toGroup := hcomp }
    refine ⟨χ, ⟨rfl, Hom.ext (BunPoint.Hom.ext h.symm hB)
      (BunPoint.Hom.ext (by
        change m.group.map ≫ g = n.group.map
        rw [m.group_map, n.group_map, h]) hG)⟩, ?_⟩
    rintro χ' ⟨hχ, hc⟩
    replace hχ : χ'.borel.map = g := hχ
    have hχg : χ'.group.map = g := χ'.group_map.trans hχ
    refine Hom.ext (BunPoint.Hom.ext hχ (m.borel.torsor.isPullback.hom_ext ?_ ?_))
      (BunPoint.Hom.ext hχg (m.group.torsor.isPullback.hom_ext ?_ ?_))
    · exact (congrArg (fun z => z.borel.torsor.hom) hc).trans hB.symm
    · change χ'.borel.torsor.hom ≫ _ = lB.hom ≫ _
      rw [χ'.borel.torsor.isPullback.w, lB.isPullback.w, hχ]
    · exact (congrArg (fun z => z.group.torsor.hom) hc).trans hG.symm
    · change χ'.group.torsor.hom ≫ _ = lG.hom ≫ _
      rw [χ'.group.torsor.isPullback.w, lG.isPullback.w, hχg]

end BunUnipotentPoint

/-- The stack `Bun_{N,F}` on algebras: the fibre of `Bun_B → Bun_T` at the torus bundle `F`.

See more: glc-i-construction-functor p.12
Convention: the source takes for F the push-out of the chosen square root of the canonical bundle along 2ρ and omits it from the notation; the induced bundle for G is part of a point. -/
def bunUnipotentStack : DerivedGeometry.ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (BunUnipotentPoint.toAlgebra P C F)
  exists_lift A _ f := BunUnipotentPoint.exists_lift A f
  isStronglyCocartesian m := BunUnipotentPoint.isStronglyCocartesian m

/-- The map `p : Bun_{N,F} → Bun_G`, taking the induced `G`-bundle.

See more: glc-i-construction-functor p.12 -/
def bunUnipotentToBunGroup :
    (bunUnipotentStack P C F).toBasedCategory ⥤ᵇ
      (bunStack C P.ambientGroup).toBasedCategory where
  obj A := A.groupPoint
  map m := m.group
  map_id _ := rfl
  map_comp _ _ := rfl
  w := CategoryTheory.Functor.ext (fun _ => rfl) fun A A' m => by
    change m.group.map = 𝟙 _ ≫ m.borel.map ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact m.group_map

end LanglandsStatement

end
