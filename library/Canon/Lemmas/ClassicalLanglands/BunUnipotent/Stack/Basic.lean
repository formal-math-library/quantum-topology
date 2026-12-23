import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Stack
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Stack.Fibred
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Stack.Local
import Mathlib.AlgebraicGeometry.Sites.Proetale

/-!
# Bundles with fixed torus bundle form a stack

A family of `B`-bundles with compatible identifications of their induced `T`-bundles on the members
of a covering sieve has a unique identification on every member, because maps out of the total
spaces are local. Hence `Bun_{N,P}` is a stack for every subcanonical topology for which `Bun_B`
is one.

## Main results

* `HopfAlgebra.BorelTorus.BunFixedTorus.isStackInGroupoids`: descent.
* `HopfAlgebra.BorelTorus.BunFixedTorus.isStackInGroupoids_etale`: the étale topology.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  Bun

namespace HopfAlgebra.BorelTorus.BunFixedTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {S : Over (Spec (CommRingCat.of k))}

/-- Forgetting the identification, as a functor over test schemes. -/
def toBunBased : BasedFunctor (BasedCategory.ofFunctor (toBase (P := P) (C := C) (F := F)))
    (BasedCategory.ofFunctor (Bun.toBase (C := C) (G := P.borelGroup))) where
  toFunctor := toBun
  w := rfl

/-- A family of objects over the test schemes over `S`, without the identifications. -/
abbrev bundleFamily
    (D : BasedFunctor (BasedCategory.ofFunctor (Over.forget S))
      (BasedCategory.ofFunctor (toBase (P := P) (C := C) (F := F)))) :
    BasedFunctor (BasedCategory.ofFunctor (Over.forget S))
      (BasedCategory.ofFunctor (Bun.toBase (C := C) (G := P.borelGroup))) :=
  D.comp toBunBased

/-- The identification at a member of a family. -/
abbrev familyToFixed
    (D : BasedFunctor (BasedCategory.ofFunctor (Over.forget S))
      (BasedCategory.ofFunctor (toBase (P := P) (C := C) (F := F)))) (a : Over S) :
    (familyObj (bundleFamily D) a).torsor.tot ⟶ F.tot :=
  (D.obj a : BunFixedTorus P C F).toFixed

theorem familyMap_toFixed
    (D : BasedFunctor (BasedCategory.ofFunctor (Over.forget S))
      (BasedCategory.ofFunctor (toBase (P := P) (C := C) (F := F)))) {a b : Over S} (f : a ⟶ b) :
    (familyMap (bundleFamily D) f).map.hom ≫ familyToFixed D b = familyToFixed D a :=
  Hom.hom_toFixed (D.map f)

variable (J : GrothendieckTopology (Over (Spec (CommRingCat.of k)))) [J.Subcanonical]
  {R : Sieve S} (hR : R ∈ J S)

include hR in
/-- An identification that agrees on the members of a covering sieve with induced ones is one of
the induced torsor. -/
theorem induces_of_local
    (E : BasedFunctor (BasedCategory.ofFunctor (Over.forget S))
      (BasedCategory.ofFunctor (Bun.toBase (C := C) (G := P.borelGroup)))) (a : Over S)
    (φ : (familyObj E a).torsor.tot ⟶ F.tot)
    (h : ∀ (b : Over S) (f : b ⟶ a), R b.hom → InducesTorusTorsor (fst C _)
      (familyObj E b).torsor F ((familyMap E f).map.hom ≫ φ)) :
    InducesTorusTorsor (fst C _) (familyObj E a).torsor F φ where
  comp_proj := hom_ext_of_sieve E J hR a fun b f hb => by
    rw [← Category.assoc, (h b f hb).comp_proj, reassoc_of% (familyMap E f).map.isPullback.w,
      whiskerLeft_fst]
  torus_equivariant := hom_ext_of_sieve_tensor E J hR a fun b f hb => by
    have := (h b f hb).torus_equivariant
    rw [reassoc_of% (familyMap E f).map.act_hom, comp_lift_assoc] at this
    simp only [lift_snd, lift_fst_assoc] at this
    simp only [comp_lift_assoc, whiskerRight_fst, whiskerRight_fst_assoc, whiskerRight_snd,
      whiskerRight_snd_assoc]
    exact this
  radical_invariant := hom_ext_of_sieve_tensor E J hR a fun b f hb => by
    have := (h b f hb).radical_invariant
    rw [reassoc_of% (familyMap E f).map.act_hom, comp_lift_assoc] at this
    simp only [lift_snd, lift_fst_assoc] at this
    simp only [comp_lift_assoc, whiskerRight_fst, whiskerRight_fst_assoc, whiskerRight_snd_assoc]
    exact this

variable (R)

/-- A family of objects over the members of a sieve, without the identifications. -/
abbrev restrictedBundles
    (D : BasedFunctor (Functor.sieveBasedCategory R)
      (BasedCategory.ofFunctor (toBase (P := P) (C := C) (F := F)))) :
    BasedFunctor (Functor.sieveBasedCategory R)
      (BasedCategory.ofFunctor (Bun.toBase (C := C) (G := P.borelGroup))) :=
  D.comp toBunBased

variable {R}

/-- `Bun_{N,P}` is a stack if `Bun_B` is. -/
theorem isStackInGroupoids
    (h : (Bun.toBase (C := C) (G := P.borelGroup)).IsStackInGroupoids J) :
    (toBase (P := P) (C := C) (F := F)).IsStackInGroupoids J where
  toIsFiberedInGroupoids := isFiberedInGroupoids
  isEquivalence_restriction {S} R hR := by
    have hp := h.isEquivalence_restriction R hR
    let p := Bun.toBase (C := C) (G := P.borelGroup)
    refine { faithful := ⟨fun {D D' α β} e => ?_⟩, full := ⟨fun {D D'} α => ?_⟩,
             essSurj := ⟨fun D => ?_⟩ }
    · have e' : BasedCategory.whiskerRight α toBunBased =
          BasedCategory.whiskerRight β toBunBased := by
        refine (p.restrictionFunctor R).map_injective ?_
        refine BasedNatTrans.ext _ _ (NatTrans.ext (funext fun b => ?_))
        exact congrArg Hom.bundle (congrArg (fun γ => γ.toNatTrans.app b) e)
      refine BasedNatTrans.ext _ _ (NatTrans.ext (funext fun a => ?_))
      exact Hom.ext (congrArg (fun γ => γ.toNatTrans.app a) e')
    · obtain ⟨β, hβ⟩ := (p.restrictionFunctor R).map_surjective
        (X := bundleFamily D) (Y := bundleFamily D') (BasedCategory.whiskerRight α toBunBased)
      have hcomp (a : Over S) :
          (β.toNatTrans.app a : familyObj (bundleFamily D) a ⟶ _).map.hom ≫ familyToFixed D' a =
            familyToFixed D a := by
        refine hom_ext_of_sieve (bundleFamily D) J hR a fun b f hb => ?_
        have hn := congrArg (fun z => z.map.hom) (β.toNatTrans.naturality f)
        change (familyMap (bundleFamily D) f).map.hom ≫
            (β.toNatTrans.app a : familyObj (bundleFamily D) a ⟶ _).map.hom =
          (β.toNatTrans.app b : familyObj (bundleFamily D) b ⟶ _).map.hom ≫
            (familyMap (bundleFamily D') f).map.hom at hn
        rw [reassoc_of% hn, familyMap_toFixed, familyMap_toFixed]
        have hα := congrArg (fun γ => γ.toNatTrans.app (R.arrows.categoryMk b.hom hb)) hβ
        refine Eq.trans ?_ (Hom.hom_toFixed (α.toNatTrans.app (R.arrows.categoryMk b.hom hb)))
        exact congrArg (fun z => z.map.hom ≫ familyToFixed D' b) hα
      let γ : D ⟶ D' :=
        { app := fun a => ⟨β.toNatTrans.app a, hcomp a⟩
          naturality := fun a b f => Hom.ext (β.toNatTrans.naturality f)
          isHomLift' := fun a => (isHomLift_toBun_iff _ _).mp (β.isHomLift' a) }
      refine ⟨γ, BasedNatTrans.ext _ _ (NatTrans.ext (funext fun b => Hom.ext ?_))⟩
      exact congrArg (fun δ => δ.toNatTrans.app b) hβ
    · let E := (p.restrictionFunctor R).objPreimage (restrictedBundles R D)
      let e := (p.restrictionFunctor R).objObjPreimageIso (restrictedBundles R D)
      let ob (b : Over S) (hb : R b.hom) : R.arrows.category := R.arrows.categoryMk b.hom hb
      let c (b : Over S) (hb : R b.hom) : (familyObj E b).torsor.tot ⟶ F.tot :=
        (e.hom.toNatTrans.app (ob b hb) : familyObj E b ⟶ _).map.hom ≫
          (D.obj (ob b hb) : BunFixedTorus P C F).toFixed
      have hc : ∀ (b b' : Over S) (j : b' ⟶ b) (hb : R b.hom) (hb' : R b'.hom),
          (familyMap E j).map.hom ≫ c b hb = c b' hb' := by
        intro b b' j hb hb'
        let j' : ob b' hb' ⟶ ob b hb := ObjectProperty.homMk j
        have hn := congrArg (fun z => z.map.hom) (e.hom.toNatTrans.naturality j')
        change (familyMap E j).map.hom ≫
            (e.hom.toNatTrans.app (ob b hb) : familyObj E b ⟶ _).map.hom =
          (e.hom.toNatTrans.app (ob b' hb') : familyObj E b' ⟶ _).map.hom ≫
            (D.map j').bundle.map.hom at hn
        exact (Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ (D.obj (ob b hb) : BunFixedTorus P C F).toFixed) hn).trans
          ((Category.assoc _ _ _).trans (congrArg
            (fun z => (e.hom.toNatTrans.app (ob b' hb') : familyObj E b' ⟶ _).map.hom ≫ z)
            (Hom.hom_toFixed (D.map j')))))
      choose φ hφ using exists_glue E J hR c hc
      have hind (a : Over S) : InducesTorusTorsor (fst C _) (familyObj E a).torsor F (φ a) := by
        refine induces_of_local J hR E a (φ a) fun b f hb => ?_
        rw [hφ a b f hb]
        have := (D.obj (ob b hb) : BunFixedTorus P C F).induces.precomp
          (e.hom.toNatTrans.app (ob b hb) : familyObj E b ⟶ _).map
        exact (congrArg (fun q => InducesTorusTorsor q (familyObj E b).torsor F (c b hb))
          (whiskerLeft_fst C _)).mp this
      have hnat {a b : Over S} (f : a ⟶ b) : (familyMap E f).map.hom ≫ φ b = φ a := by
        refine hom_ext_of_sieve E J hR a fun i g hi => ?_
        rw [hφ a i g hi, ← Category.assoc, ← comp_hom,
          ← show familyMap E (g ≫ f) = familyMap E g ≫ familyMap E f from E.map_comp _ _,
          hφ b i (g ≫ f) hi]
      let D' : BasedFunctor (BasedCategory.ofFunctor (Over.forget S))
          (BasedCategory.ofFunctor (toBase (P := P) (C := C) (F := F))) :=
        { obj := fun a => ⟨familyObj E a, φ a, hind a⟩
          map := fun f => ⟨familyMap E f, hnat f⟩
          map_id := fun a => Hom.ext (E.map_id a)
          map_comp := fun f g => Hom.ext (E.map_comp f g)
          w := E.w }
      have he (b : R.arrows.category) :
          (e.hom.toNatTrans.app b : familyObj E b.obj ⟶ _).map.hom ≫
            (D.obj b : BunFixedTorus P C F).toFixed = φ b.obj := by
        have := hφ b.obj b.obj (𝟙 _) b.property
        rw [show familyMap E (𝟙 b.obj) = 𝟙 _ from E.map_id _, id_hom, Category.id_comp] at this
        exact this.symm
      have hinv (b : R.arrows.category) :
          (e.inv.toNatTrans.app b : _ ⟶ familyObj E b.obj).map.hom ≫ φ b.obj =
            (D.obj b : BunFixedTorus P C F).toFixed := by
        have := congrArg (fun γ => (γ.toNatTrans.app b).map.hom) e.inv_hom_id
        refine (congrArg (fun z => (e.inv.toNatTrans.app b : _ ⟶ familyObj E b.obj).map.hom ≫ z)
          (he b)).symm.trans ?_
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (D.obj b : BunFixedTorus P C F).toFixed) this).trans
            (Category.id_comp _))
      refine ⟨D', ⟨BasedNatIso.mkNatIso (NatIso.ofComponents (fun b =>
        { hom := ⟨e.hom.toNatTrans.app b, he b⟩
          inv := ⟨e.inv.toNatTrans.app b, hinv b⟩
          hom_inv_id := Hom.ext (congrArg (fun γ => γ.toNatTrans.app b) e.hom_inv_id)
          inv_hom_id := Hom.ext (congrArg (fun γ => γ.toNatTrans.app b) e.inv_hom_id) })
        (fun {b b'} j => Hom.ext (e.hom.toNatTrans.naturality j)))
        fun b => (isHomLift_toBun_iff _ _).mp (e.hom.isHomLift' b)⟩⟩

/-- `Bun_{N,P}` is a stack for the étale topology. -/
theorem isStackInGroupoids_etale :
    (toBase (P := P) (C := C) (F := F)).IsStackInGroupoids
      (Scheme.etaleTopology.over (Spec (CommRingCat.of k))) := by
  have : Scheme.etaleTopology.{u}.Subcanonical := .of_le Scheme.etaleTopology_le_proetaleTopology
  have : IsAffineHom P.borelGroup.hom := inferInstanceAs
    (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (H ⧸ P.borel)))))
  exact isStackInGroupoids _ ClassicalLanglands.Bun.isStackInGroupoids

end HopfAlgebra.BorelTorus.BunFixedTorus
