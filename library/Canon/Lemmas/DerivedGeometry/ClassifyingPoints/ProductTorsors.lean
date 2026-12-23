import Canon.Lemmas.AffineGroup.Torsor.Product
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.InducedTorsors

/-!
# Products of locally trivial torsors

Over an affine scheme a torsor of `Spec H` and one of `Spec K` have a product, a torsor of the
product of the groups.  It is locally trivial when both are, natural in the pair, and induces both
torsors along the projections of the groups.

## Main definitions

* `HopfAlgebra.AffineTorsor.prodFst`, `HopfAlgebra.AffineTorsor.prodSnd`: the projections.
* `DerivedGeometry.ClassicalPrestack.torsorPairs k H K`: the prestack of pairs of torsors.
* `DerivedGeometry.TorsorPair.prod`: the product, a morphism to the torsors of `Spec (H ⊗ K)`.

## Main results

* `DerivedGeometry.TorsorPair.fstInduced`, `DerivedGeometry.TorsorPair.sndInduced`: the product
  induces the two torsors.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra HopfAlgebra.AffineTorsor TensorProduct RightComodule
open RightComodule.IsAlgebraCoaction FDComod LanglandsSpectral

namespace HopfAlgebra.AffineTorsor

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K] [HopfAlgebra k K]

variable (k H K) in
/-- The trivial torsor of a product of groups maps to the product of the trivial torsors. -/
def unitProd : Hom (AlgHom.id k k) (unit k (H ⊗[k] K)) ((unit k H).prod (unit k K)) where
  toAlgHom := AlgHom.id k (H ⊗[k] K)
  isEquivariant := by
    have h (z : (H ⊗[k] K) ⊗[k] (H ⊗[k] K)) :
        Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] K)) (AlgHom.id k (H ⊗[k] K)) z = z :=
      DFunLike.congr_fun Algebra.TensorProduct.map_id z
    refine (isEquivariant_iff_algHom (unit k (H ⊗[k] K)).isAlgebraCoaction
      ((unit k H).prod (unit k K)).isAlgebraCoaction).2
        (algHom_relTensor_ext (fun a ↦ ?_) fun b ↦ ?_)
    · exact (h _).trans
        ((CoalgHomClass.map_comp_comul_apply (includeLeftBialgHom k H K) a).symm.trans
          (prod_coact_tmul_one (unit k H) (unit k K) a).symm)
    · exact (h _).trans
        ((CoalgHomClass.map_comp_comul_apply (includeRightBialgHom k H K) b).symm.trans
          (prod_coact_one_tmul (unit k H) (unit k K) b).symm)
  map_algebraMap _ := rfl

/-- **The product of locally trivial torsors is locally trivial.** -/
theorem IsLocallyTrivial.prod {B : Type u} [CommRing B] [Algebra k B] {U : AffineTorsor k H B}
    {V : AffineTorsor k K B} (hU : U.IsLocallyTrivial) (hV : V.IsLocallyTrivial) :
    (U.prod V).IsLocallyTrivial := by
  obtain ⟨S, _, _, f, hf₁, hf₂, U₁, ⟨u⟩, ⟨v⟩⟩ := hU
  obtain ⟨S', _, _, f', hf₁', hf₂', V₂, ⟨u'⟩, ⟨v'⟩⟩ := hV.of_hom (V.baseChangeHom f)
  let c := U₁.baseChangeHom f'
  exact ⟨S', inferInstance, inferInstance, f'.comp f,
    RingHom.Etale.stableUnderComposition _ _ hf₁ hf₁',
    RingHom.FaithfullyFlat.stableUnderComposition _ _ hf₂ hf₂', _,
    ⟨(c.comp u fun _ ↦ rfl).prod (u'.comp (V.baseChangeHom f) fun _ ↦ rfl)⟩,
    ⟨((c.mapTrivialisation v).prod v').comp (unitProd k H K) fun _ ↦ rfl⟩⟩

variable {B : Type u} [CommRing B] [Algebra k B] (U : AffineTorsor k H B) (V : AffineTorsor k K B)

/-- The projection of a product of torsors to the first factor. -/
def prodFst : HomAlong (includeLeftBialgHom k H K) (AlgHom.id k B) U (U.prod V) where
  toAlgHom := (Algebra.TensorProduct.includeLeft : U.A →ₐ[B] U.A ⊗[B] V.A).restrictScalars k
  coact_apply := prod_coact_tmul_one U V
  map_algebraMap _ := rfl

/-- The projection of a product of torsors to the second factor. -/
def prodSnd : HomAlong (includeRightBialgHom k H K) (AlgHom.id k B) V (U.prod V) where
  toAlgHom := (Algebra.TensorProduct.includeRight : V.A →ₐ[B] U.A ⊗[B] V.A).restrictScalars k
  coact_apply := prod_coact_one_tmul U V
  map_algebraMap := (Algebra.TensorProduct.includeRight : V.A →ₐ[B] U.A ⊗[B] V.A).commutes

end HopfAlgebra.AffineTorsor

namespace DerivedGeometry

variable (k H K : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K] [HopfAlgebra k K]

/-- A pair of locally trivial torsors under two groups over some algebra. -/
structure TorsorPair : Type (u + 1) where
  /-- The algebra. -/
  base : CommAlgCat.{u} k
  /-- The first torsor. -/
  left : AffineTorsor k H base
  /-- The second torsor. -/
  right : AffineTorsor k K base
  /-- The first torsor is locally trivial. -/
  isLocallyTrivial_left : left.IsLocallyTrivial
  /-- The second torsor is locally trivial. -/
  isLocallyTrivial_right : right.IsLocallyTrivial

namespace TorsorPair

variable {k H K}

/-- A morphism of pairs of torsors: a map of algebras and maps of both torsors over it. -/
structure Hom (a b : TorsorPair k H K) where
  /-- The map of algebras. -/
  base : a.base ⟶ b.base
  /-- The map of the first torsors. -/
  left : AffineTorsor.Hom base.hom a.left b.left
  /-- The map of the second torsors. -/
  right : AffineTorsor.Hom base.hom a.right b.right

/-- Morphisms of pairs are equal when their three maps of algebras are. -/
@[ext]
theorem Hom.ext {a b : TorsorPair k H K} {f g : Hom a b} (h : f.base = g.base)
    (hl : f.left.toAlgHom = g.left.toAlgHom) (hr : f.right.toAlgHom = g.right.toAlgHom) :
    f = g := by
  obtain ⟨fb, fl, fr⟩ := f
  obtain ⟨gb, gl, gr⟩ := g
  dsimp only at h
  subst h
  exact congrArg₂ _ (AffineTorsor.Hom.ext hl) (AffineTorsor.Hom.ext hr)

instance category : Category.{u} (TorsorPair k H K) where
  Hom := Hom
  id a := ⟨𝟙 a.base, .id a.left, .id a.right⟩
  comp f g := ⟨f.base ≫ g.base, g.left.comp f.left fun _ ↦ rfl, g.right.comp f.right fun _ ↦ rfl⟩
  id_comp _ := Hom.ext (Category.id_comp _) (AlgHom.comp_id _) (AlgHom.comp_id _)
  comp_id _ := Hom.ext (Category.comp_id _) (AlgHom.id_comp _) (AlgHom.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (AlgHom.comp_assoc _ _ _).symm
    (AlgHom.comp_assoc _ _ _).symm

variable (k H K) in
/-- The algebra under a pair of torsors. -/
def forget : TorsorPair k H K ⥤ CommAlgCat.{u} k where
  obj a := a.base
  map f := f.base

end TorsorPair

/-- The prestack of pairs of locally trivial torsors under `Spec H` and `Spec K`. -/
def ClassicalPrestack.torsorPairs : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (TorsorPair.forget k H K)
  exists_lift a S f :=
    let b : TorsorPair k H K := ⟨S, a.left.baseChange f.hom, a.right.baseChange f.hom,
      a.isLocallyTrivial_left.of_hom (a.left.baseChangeHom f.hom),
      a.isLocallyTrivial_right.of_hom (a.right.baseChangeHom f.hom)⟩
    let φ : a ⟶ b := ⟨f, a.left.baseChangeHom f.hom, a.right.baseChangeHom f.hom⟩
    ⟨b, φ, IsHomLift.map (TorsorPair.forget k H K) φ⟩
  isStronglyCocartesian {a b} φ := isStronglyCocartesian_of_unique _ φ fun {c} g ψ h => by
    have hb (x : a.base) : ψ.base.hom x = g.hom (φ.base.hom x) :=
      DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x
    obtain ⟨e, he, hu⟩ := φ.left.existsUnique_extend hb ψ.left
    obtain ⟨e', he', hu'⟩ := φ.right.existsUnique_extend hb ψ.right
    refine ⟨⟨g, e, e'⟩, ⟨rfl, TorsorPair.Hom.ext h.symm he he'⟩, fun χ hχ => ?_⟩
    obtain ⟨rfl, hc⟩ := hχ
    exact TorsorPair.Hom.ext rfl
      (congrArg AffineTorsor.Hom.toAlgHom
        (hu χ.left (congrArg (fun m : TorsorPair.Hom a c => m.left.toAlgHom) hc)))
      (congrArg AffineTorsor.Hom.toAlgHom
        (hu' χ.right (congrArg (fun m : TorsorPair.Hom a c => m.right.toAlgHom) hc)))

namespace TorsorPair

variable {k H K}

/-- The first torsor of a pair. -/
def fst : (ClassicalPrestack.torsorPairs k H K).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.torsors k H).toBasedCategory where
  toFunctor :=
    { obj := fun a : TorsorPair k H K ↦
        (⟨a.base, a.left, a.isLocallyTrivial_left⟩ : LocallyTrivialTorsor k H)
      map := fun f ↦ ⟨f.base, f.left⟩ }
  w := rfl

/-- The second torsor of a pair. -/
def snd : (ClassicalPrestack.torsorPairs k H K).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.torsors k K).toBasedCategory where
  toFunctor :=
    { obj := fun a : TorsorPair k H K ↦
        (⟨a.base, a.right, a.isLocallyTrivial_right⟩ : LocallyTrivialTorsor k K)
      map := fun f ↦ ⟨f.base, f.right⟩ }
  w := rfl

/-- The product of a pair of torsors as a functor. -/
def prodFunctor : TorsorPair k H K ⥤ LocallyTrivialTorsor k (H ⊗[k] K) where
  obj a := ⟨a.base, a.left.prod a.right, a.isLocallyTrivial_left.prod a.isLocallyTrivial_right⟩
  map f := ⟨f.base, f.left.prod f.right⟩
  map_id a := LocallyTrivialTorsor.Hom.ext rfl
    (congrArg Hom.toAlgHom (AffineTorsor.Hom.prod_id a.left a.right))
  map_comp f g := LocallyTrivialTorsor.Hom.ext rfl (congrArg Hom.toAlgHom
    (AffineTorsor.Hom.prod_comp (fun _ ↦ rfl) f.left f.right g.left g.right))

/-- **The product of a pair of torsors**, a morphism of prestacks. -/
def prod : (ClassicalPrestack.torsorPairs k H K).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.torsors k (H ⊗[k] K)).toBasedCategory where
  toFunctor := prodFunctor
  w := rfl

variable [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k K]
  [Algebra.FinitePresentation k (H ⊗[k] K)]

/-- **The product of two torsors induces the first** along the projection of the groups. -/
def fstInduced : fst (k := k) (H := H) (K := K) ⟶
    prod.comp (torsorInduction (includeLeftBialgHom k H K)) where
  toNatTrans := toInducedTorsors (F := prodFunctor) (G := fst.toFunctor) (fun a ↦ 𝟙 a.base)
    (fun a ↦ prodFst a.left a.right) (fun _ ↦ rfl) fun {_ b} m ↦ AlgHom.ext fun x ↦
      ((Hom.prod_tmul m.left m.right x 1).trans
        (congrArg (m.left.toAlgHom x ⊗ₜ[b.base] ·) (map_one m.right.toAlgHom))).symm
  isHomLift' a := IsHomLift.map (LocallyTrivialTorsor.forget k H)
    (show (⟨a.base, _, _⟩ : LocallyTrivialTorsor k H) ⟶ ⟨a.base, _, _⟩ from
      ⟨𝟙 a.base, fromInducedTorsor (prodFst a.left a.right)⟩)

/-- **The product of two torsors induces the second** along the projection of the groups. -/
def sndInduced : snd (k := k) (H := H) (K := K) ⟶
    prod.comp (torsorInduction (includeRightBialgHom k H K)) where
  toNatTrans := toInducedTorsors (F := prodFunctor) (G := snd.toFunctor) (fun a ↦ 𝟙 a.base)
    (fun a ↦ prodSnd a.left a.right) (fun _ ↦ rfl) fun {_ b} m ↦ AlgHom.ext fun x ↦
      ((Hom.prod_tmul m.left m.right 1 x).trans
        (congrArg (· ⊗ₜ[b.base] m.right.toAlgHom x) (map_one m.left.toAlgHom))).symm
  isHomLift' a := IsHomLift.map (LocallyTrivialTorsor.forget k K)
    (show (⟨a.base, _, _⟩ : LocallyTrivialTorsor k K) ⟶ ⟨a.base, _, _⟩ from
      ⟨𝟙 a.base, fromInducedTorsor (prodSnd a.left a.right)⟩)

end TorsorPair

end DerivedGeometry
